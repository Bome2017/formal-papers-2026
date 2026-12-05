module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Kamiyama, "Small-Scale Magnitude
   Below One for Cyclic Two-Chunk Finite Metric Spaces", arXiv:2606.00707,
   https://arxiv.org/abs/2606.00707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00707.MagnitudeFormula

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Scale Magnitude Bounds and Realizability Below One

This module formalizes Section 5 of Tsubasa Kamiyama, *Small-Scale Magnitude Below One for
Cyclic Two-Chunk Finite Metric Spaces* (`arXiv:2606.00707v1`):

1. **The cases `n = 3, 4, 5` (Proposition 5.1)**:
   `twoChunkOmega_nonneg_of_le_five`, `exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five`, and
   `one_le_of_hasSmallScaleMagnitudeLimit_of_le_five`, proving that every balanced two-chunk
   cyclic metric space with `3 ≤ n ≤ 5` has small-scale magnitude limit at least `1`.
2. **The case `n = 6` (Proposition 5.2)**:
   `one_le_of_hasSmallScaleMagnitudeLimit_of_six_k_ne_two` (no balanced space with `k ∈ {1, 3}`
   has small-scale limit below `1`), `exists_twoChunkSpace_six_two_limit_eq` (for `k = 2`, every
   `R ∈ ℝ \ {1}` is realized), and `exists_twelve_point_metricSpace_smallScaleLimit_lt_one`.
3. **The cases `n ≥ 7` (Proposition 5.3)**:
   `exists_twoChunkSpace_ge_seven_limit_eq`, proving that for every `n ≥ 7`,
   `2 ≤ k ≤ ⌊n/2⌋`, and `R ∈ ℝ \ {1}`, there exists a balanced
   `(n, k; α, β, γ, δ)`-two-chunk cyclic metric space with small-scale magnitude limit `R`.

## Main declarations

* `Papers.arxiv_2606_00707.exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five`,
  `Papers.arxiv_2606_00707.one_le_of_hasSmallScaleMagnitudeLimit_of_le_five`:
  small-scale magnitude lower bound `L ≥ 1` for `3 ≤ n ≤ 5` (Proposition 5.1).
* `Papers.arxiv_2606_00707.one_le_of_hasSmallScaleMagnitudeLimit_of_six_k_ne_two`,
  `Papers.arxiv_2606_00707.exists_twoChunkSpace_six_two_limit_eq`,
  `Papers.arxiv_2606_00707.exists_twelve_point_metricSpace_smallScaleLimit_lt_one`:
  dichotomy at `n = 6` and existence of a 12-point space with small-scale limit `< 1`
  (Proposition 5.2).
* `Papers.arxiv_2606_00707.exists_twoChunkSpace_ge_seven_limit_eq`:
  realizability of every `R ∈ ℝ \ {1}` for `n ≥ 7` and `2 ≤ k ≤ ⌊n/2⌋` (Proposition 5.3).

## Source correspondence

* Source preprint: `small_scale_magnitude_v1.tex`
  (`arXiv:2606.00707v1`).
* `\label{prop:n-3-4-5}`: `twoChunkOmega_nonneg_of_le_five`,
  `exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five`,
  `one_le_of_hasSmallScaleMagnitudeLimit_of_le_five`.
* `\label{prop:n-six}`: `one_le_of_hasSmallScaleMagnitudeLimit_of_six_k_ne_two`,
  `exists_twoChunkSpace_six_two_limit_eq`,
  `exists_twelve_point_metricSpace_smallScaleLimit_lt_one`.
* `\label{prop:n-geq-seven}`: `exists_twoChunkSpace_ge_seven_limit_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2606_00707

/-! ### 1. Analytical and algebraic helpers -/

private lemma tendsto_pos_div_neg_atBot {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f l (𝓝 c)) (hg0 : Tendsto g l (𝓝 0)) (hg_neg : ∀ᶠ x in l, g x < 0) :
    Tendsto (fun x ↦ f x / g x) l atBot := by
  have hginv : Tendsto (fun x ↦ (g x)⁻¹) l atBot :=
    tendsto_inv_nhdsLT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg0 hg_neg)
  simpa only [div_eq_mul_inv] using hf.pos_mul_atBot hc hginv

private lemma tendsto_pos_div_pos_atTop {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f l (𝓝 c)) (hg0 : Tendsto g l (𝓝 0)) (hg_pos : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x ↦ f x / g x) l atTop := by
  have hginv : Tendsto (fun x ↦ (g x)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg0 hg_pos)
  simpa only [div_eq_mul_inv] using hf.pos_mul_atTop hc hginv

private lemma eventually_ne_zero_of_three_derivs {f f' f'' f''' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0)
    (hff' : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'f'' : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hf''f''' : ∀ t : ℝ, HasDerivAt f'' (f''' t) t)
    (hf'''_cont : ContinuousAt f''' 0)
    (hf'''0 : f''' 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, f t ≠ 0 := by
  have h3 : ∀ᶠ t in 𝓝[>] 0, f''' t ≠ 0 :=
    (hf'''_cont.eventually_ne hf'''0).filter_mono nhdsWithin_le_nhds
  have hstep : ∀ {g g' : ℝ → ℝ}, g 0 = 0 → (∀ t, HasDerivAt g (g' t) t) →
      (∀ᶠ t in 𝓝[>] 0, g' t ≠ 0) → ∀ᶠ t in 𝓝[>] 0, g t ≠ 0 := by
    intro g g' hg0 hgg' hg'ne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg'ne ⊢
    obtain ⟨ε, hε, hne⟩ := hg'ne
    refine ⟨ε, hε, fun t ht_dist ht0 hgt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht_dist
    have hcont : ContinuousOn g (Icc 0 t) :=
      fun x _ ↦ (hgg' x).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_zero ht0 hcont (hg0.trans hgt.symm)
      (fun x _ ↦ hgg' x)
    have hc_dist : dist c 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact lt_trans hc.2 ht_dist
    exact hne hc_dist hc.1 hgc
  exact hstep hf0 hff' (hstep hf'0 hf'f'' (hstep hf''0 hf''f''' h3))

private lemma hasSmallScaleMagnitudeLimit_one_of_k_one_eq {n : ℕ} (hn : 3 ≤ n)
    {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (_hδ : 0 < δ)
    (hD : IsDistanceMatrix (twoChunkMatrix n 1 α α γ δ))
    (hbal : IsBalanced n 1 α α γ δ) (heq : |γ - δ| = α) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n 1 α α γ δ hD) 1 := by
  have hn1 : 1 ≤ n := by omega
  have hbal' : γ + ((n : ℝ) - 1) * δ = ((n : ℝ) - 1) * α := by
    rw [isBalanced_def] at hbal
    simp only [Nat.cast_one, one_mul] at hbal
    linarith
  have hγδ : γ = δ + α := by
    rcases le_total δ γ with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at heq; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at heq
      have h0 : (n : ℝ) * γ = 0 := by linear_combination hbal' - ((n : ℝ) - 1) * heq
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hγ0 : γ = 0 := (mul_eq_zero.mp h0).resolve_left hn0
      linarith
  have hδ_eq : (n : ℝ) * δ = ((n : ℝ) - 2) * α := by linarith
  let f : ℝ → ℝ := fun t ↦ twoChunkA n α t - twoChunkC n 1 γ δ t
  let f' : ℝ → ℝ := fun t ↦ twoChunkADeriv n α t - twoChunkCDeriv n 1 γ δ t
  let f'' : ℝ → ℝ := fun t ↦ twoChunkASecondDeriv n α t - twoChunkCSecondDeriv n 1 γ δ t
  let f''' : ℝ → ℝ := fun t ↦
    -α ^ 3 * ((n : ℝ) - 1) * Real.exp (-t * α) -
      (-γ ^ 3 * Real.exp (-t * γ) - δ ^ 3 * ((n : ℝ) - 1) * Real.exp (-t * δ))
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by
    simp only [f', twoChunkADeriv_def, twoChunkCDeriv_def, Nat.cast_one, neg_zero, zero_mul,
      Real.exp_zero, mul_one]
    linarith
  have hf''0 : f'' 0 = 0 := by
    simp only [f'', twoChunkASecondDeriv_def, twoChunkCSecondDeriv_def, Nat.cast_one, neg_zero,
      zero_mul, Real.exp_zero, mul_one]
    have hsq : (n : ℝ) * (γ ^ 2 + ((n : ℝ) - 1) * δ ^ 2) =
        (n : ℝ) * (((n : ℝ) - 1) * α ^ 2) := by
      calc (n : ℝ) * (γ ^ 2 + ((n : ℝ) - 1) * δ ^ 2)
          = (γ + ((n : ℝ) - 1) * δ) ^ 2 + ((n : ℝ) - 1) * (γ - δ) ^ 2 := by ring
        _ = (((n : ℝ) - 1) * α) ^ 2 + ((n : ℝ) - 1) * α ^ 2 := by rw [hbal', hγδ]; ring
        _ = (n : ℝ) * (((n : ℝ) - 1) * α ^ 2) := by ring
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq' : γ ^ 2 + ((n : ℝ) - 1) * δ ^ 2 = ((n : ℝ) - 1) * α ^ 2 :=
      mul_left_cancel₀ hn0 hsq
    linarith
  have hf'''0 : f''' 0 ≠ 0 := by
    simp only [f''', neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hcube : (n : ℝ) ^ 3 * (-α ^ 3 * ((n : ℝ) - 1) - (-γ ^ 3 - δ ^ 3 * ((n : ℝ) - 1))) =
        2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (n : ℝ) * α ^ 3 := by
      have hγn : (n : ℝ) * γ = (2 * (n : ℝ) - 2) * α := by
        linear_combination hbal' + ((n : ℝ) - 1) * hγδ
      calc (n : ℝ) ^ 3 * (-α ^ 3 * ((n : ℝ) - 1) - (-γ ^ 3 - δ ^ 3 * ((n : ℝ) - 1)))
          = ((n : ℝ) * γ) ^ 3 + ((n : ℝ) - 1) * ((n : ℝ) * δ) ^ 3 -
              (n : ℝ) ^ 3 * ((n : ℝ) - 1) * α ^ 3 := by ring
        _ = ((2 * (n : ℝ) - 2) * α) ^ 3 + ((n : ℝ) - 1) * (((n : ℝ) - 2) * α) ^ 3 -
              (n : ℝ) ^ 3 * ((n : ℝ) - 1) * α ^ 3 := by rw [hγn, hδ_eq]
        _ = 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (n : ℝ) * α ^ 3 := by ring
    intro hzero
    rw [hzero, mul_zero] at hcube
    have hpos : 0 < 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (n : ℝ) * α ^ 3 := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (n : ℝ) := by linarith
      positivity
    linarith
  have hff' : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hA : HasDerivAt (twoChunkA n α) (twoChunkADeriv n α t) t := by
      rw [show twoChunkA n α = fun s ↦ 1 + ((n : ℝ) - 1) * Real.exp (-s * α) from
        funext (twoChunkA_def n α), twoChunkADeriv_def]
      have h1 : HasDerivAt (fun s ↦ -s * α) (-α) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const α)
      convert ((h1.exp).const_mul ((n : ℝ) - 1)).const_add 1 using 1; ring
    have hC : HasDerivAt (twoChunkC n 1 γ δ) (twoChunkCDeriv n 1 γ δ t) t := by
      have h1 : HasDerivAt (fun s ↦ -s * γ) (-γ) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const γ)
      have h2 : HasDerivAt (fun s ↦ -s * δ) (-δ) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const δ)
      convert (h1.exp.const_mul (1 : ℝ)).add (h2.exp.const_mul ((n : ℝ) - 1)) using 1
      · ext s; simp [twoChunkC_def]
      · simp [twoChunkCDeriv_def]; ring
    exact hA.sub hC
  have hf'f'' : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have hA : HasDerivAt (twoChunkADeriv n α) (twoChunkASecondDeriv n α t) t := by
      rw [show twoChunkADeriv n α = fun s ↦ -α * ((n : ℝ) - 1) * Real.exp (-s * α) from
        funext (twoChunkADeriv_def n α), twoChunkASecondDeriv_def]
      have h1 : HasDerivAt (fun s ↦ -s * α) (-α) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const α)
      convert (h1.exp.const_mul (-α * ((n : ℝ) - 1))) using 1; ring
    have hC : HasDerivAt (twoChunkCDeriv n 1 γ δ) (twoChunkCSecondDeriv n 1 γ δ t) t := by
      have h1 : HasDerivAt (fun s ↦ -s * γ) (-γ) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const γ)
      have h2 : HasDerivAt (fun s ↦ -s * δ) (-δ) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const δ)
      convert (h1.exp.const_mul (-γ * 1)).add (h2.exp.const_mul (-δ * ((n : ℝ) - 1))) using 1
      · ext s; simp [twoChunkCDeriv_def]; ring
      · simp [twoChunkCSecondDeriv_def]; ring
    exact hA.sub hC
  have hf''f''' : ∀ t, HasDerivAt f'' (f''' t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ -s * α) (-α) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const α)
    have h2 : HasDerivAt (fun s ↦ -s * γ) (-γ) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const γ)
    have h3 : HasDerivAt (fun s ↦ -s * δ) (-δ) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const δ)
    have hfn : f'' = fun s ↦
        (α ^ 2 * ((n : ℝ) - 1) * Real.exp (-s * α)) -
          (γ ^ 2 * (1 : ℕ) * Real.exp (-s * γ) +
            δ ^ 2 * ((n : ℝ) - (1 : ℕ)) * Real.exp (-s * δ)) := by
      ext s
      simp only [f'', twoChunkASecondDeriv_def, twoChunkCSecondDeriv_def]
    rw [hfn]
    dsimp only [f''']
    convert (h1.exp.const_mul (α ^ 2 * ((n : ℝ) - 1))).sub
      ((h2.exp.const_mul (γ ^ 2 * (1 : ℕ))).add
        (h3.exp.const_mul (δ ^ 2 * ((n : ℝ) - (1 : ℕ))))) using 1
    simp; ring
  have hf'''_cont : ContinuousAt f''' 0 := by
    dsimp [f''']; fun_prop
  have hf_ne : ∀ᶠ t in 𝓝[>] 0, f t ≠ 0 :=
    eventually_ne_zero_of_three_derivs hf0 hf'0 hf''0 hff' hf'f'' hf''f''' hf'''_cont hf'''0
  have hsum_pos : ∀ t : ℝ, 0 < twoChunkA n α t + twoChunkC n 1 γ δ t := by
    intro t
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 0 ≤ ((n : ℝ) - 1) * Real.exp (-t * α) := by positivity
    have h2 : 0 < (1 : ℕ) * Real.exp (-t * γ) := by positivity
    have h3 : 0 ≤ ((n : ℝ) - (1 : ℕ)) * Real.exp (-t * δ) := by
      simp only [Nat.cast_one]; positivity
    rw [twoChunkA_def, twoChunkC_def]
    linarith
  have hD_ne : ∀ᶠ t in 𝓝[>] 0, twoChunkDen n 1 α α γ δ t ≠ 0 := by
    filter_upwards [hf_ne] with t hft
    have hfac : twoChunkDen n 1 α α γ δ t =
        f t * (twoChunkA n α t + twoChunkC n 1 γ δ t) := by
      dsimp only [f]
      simp only [twoChunkDen_def, twoChunkA_def, twoChunkB_def, twoChunkC_def]
      ring
    rw [hfac]
    exact mul_ne_zero hft (hsum_pos t).ne'
  have hlim_quot : Tendsto (fun t ↦ 2 * (n : ℝ) / (twoChunkA n α t + twoChunkC n 1 γ δ t))
      (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun t ↦ 2 * (n : ℝ) / (twoChunkA n α t + twoChunkC n 1 γ δ t)) := by
      simp only [twoChunkA_def, twoChunkC_def]
      refine Continuous.div continuous_const ?_ (fun t ↦ (hsum_pos t).ne')
      fun_prop
    have h0 := hcont.tendsto 0
    have hval : 2 * (n : ℝ) / (twoChunkA n α 0 + twoChunkC n 1 γ δ 0) = 1 := by
      simp only [twoChunkA_zero, twoChunkC_zero]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    rw [hval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
  refine hlim_quot.congr' ?_
  filter_upwards [eventually_metricMagnitude_twoChunkSpace_eq hn1 hD hD_ne, hf_ne] with t hmag hft
  rw [hmag]
  have hnum : twoChunkNum n 1 α α γ δ t = 2 * (n : ℝ) * f t := by
    dsimp only [f]
    simp only [twoChunkNum_def, twoChunkA_def, twoChunkB_def, twoChunkC_def]
    ring
  have hden : twoChunkDen n 1 α α γ δ t = f t * (twoChunkA n α t + twoChunkC n 1 γ δ t) := by
    dsimp only [f]
    simp only [twoChunkDen_def, twoChunkA_def, twoChunkB_def, twoChunkC_def]
    ring
  rw [hnum, hden]
  have hs0 : twoChunkA n α t + twoChunkC n 1 γ δ t ≠ 0 := (hsum_pos t).ne'
  field_simp [hft, hs0]

/-! ### 2. The cases `n = 3, 4, 5` (Proposition 5.1) -/

private lemma sq_sub_le_of_abs_le {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]
  exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (le_trans (abs_nonneg _) h)]; exact h)

private lemma omega_k_one_nonneg {n : ℕ} (hn : 3 ≤ n) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hdiff : |γ - δ| ≤ min α β) :
    0 ≤ twoChunkOmega n 1 α β γ δ ∧
      (twoChunkOmega n 1 α β γ δ = 0 → α = β ∧ |γ - δ| = α) := by
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hsq1 : (γ - δ) ^ 2 ≤ α ^ 2 := sq_sub_le_of_abs_le (le_trans hdiff (min_le_left _ _))
  have hsq2 : (γ - δ) ^ 2 ≤ β ^ 2 := sq_sub_le_of_abs_le (le_trans hdiff (min_le_right _ _))
  have hid : twoChunkOmega n 1 α β γ δ =
      2 * ((n : ℝ) - 1) * ((α ^ 2 - (γ - δ) ^ 2) + (β ^ 2 - (γ - δ) ^ 2)) := by
    rw [twoChunkOmega_def]
    simp only [Nat.cast_one]
    ring
  rw [hid]
  refine ⟨by nlinarith, fun h0 ↦ ?_⟩
  have hsum0 : (α ^ 2 - (γ - δ) ^ 2) + (β ^ 2 - (γ - δ) ^ 2) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by positivity)
  have ha_eq : α = |γ - δ| := by nlinarith [abs_nonneg (γ - δ), sq_abs (γ - δ)]
  have hb_eq : β = |γ - δ| := by nlinarith [abs_nonneg (γ - δ), sq_abs (γ - δ)]
  exact ⟨ha_eq.trans hb_eq.symm, ha_eq.symm⟩

private lemma unpack_two_chunk_upper {α β γ δ : ℝ}
    (h2g : max α β ≤ 2 * γ) (h2d : max α β ≤ 2 * δ) :
    α ≤ 2 * γ ∧ β ≤ 2 * γ ∧ α ≤ 2 * δ ∧ β ≤ 2 * δ :=
  ⟨le_trans (le_max_left _ _) h2g, le_trans (le_max_right _ _) h2g,
    le_trans (le_max_left _ _) h2d, le_trans (le_max_right _ _) h2d⟩

private lemma omega_four_two_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h2g : max α β ≤ 2 * γ) (h2d : max α β ≤ 2 * δ) (hbal : IsBalanced 4 2 α β γ δ) :
    0 < twoChunkOmega 4 2 α β γ δ := by
  obtain ⟨hga, hgb, hda, hdb⟩ := unpack_two_chunk_upper h2g h2d
  rw [isBalanced_def] at hbal; norm_num at hbal
  rw [twoChunkOmega_def]; norm_num
  rcases le_total β α with hba | hab
  · have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (3 * β - α) / 4)
    nlinarith
  · have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (3 * α - β) / 4)
    nlinarith

private lemma omega_five_two_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h2g : max α β ≤ 2 * γ) (h2d : max α β ≤ 2 * δ) (hbal : IsBalanced 5 2 α β γ δ) :
    0 < twoChunkOmega 5 2 α β γ δ := by
  obtain ⟨hga, hgb, hda, hdb⟩ := unpack_two_chunk_upper h2g h2d
  rw [isBalanced_def] at hbal; norm_num at hbal
  rw [twoChunkOmega_def]; norm_num
  rcases le_total β α with hba | hab
  · have h4 : α ≤ 4 * β := by linarith
    have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (4 * β - α) / 4)
    nlinarith
  · have h4 : β ≤ 4 * α := by linarith
    have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (4 * α - β) / 4)
    nlinarith

/-- For `3 ≤ n ≤ 5` and `1 ≤ k ≤ ⌊n/2⌋`, any balanced valid parameter tuple satisfies
`Ω_{n,k}(α, β, γ, δ) ≥ 0`, with equality only when `k = 1`, `α = β`, and `|γ - δ| = α`. -/
theorem twoChunkOmega_nonneg_of_le_five {n k : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) :
    0 ≤ twoChunkOmega n k α β γ δ ∧
      (twoChunkOmega n k α β γ δ = 0 → k = 1 ∧ α = β ∧ |γ - δ| = α) := by
  obtain ⟨h2γ_cond, h2δ, _, hdiff⟩ :=
    (isDistanceMatrix_twoChunkMatrix_iff hn3 hk1 hkn hα hβ hγ hδ).mp hD
  interval_cases n <;> interval_cases k
  · obtain ⟨h0, heq⟩ := omega_k_one_nonneg (n := 3) (by decide) hα hβ hdiff
    exact ⟨h0, fun h ↦ ⟨rfl, heq h⟩⟩
  · obtain ⟨h0, heq⟩ := omega_k_one_nonneg (n := 4) (by decide) hα hβ hdiff
    exact ⟨h0, fun h ↦ ⟨rfl, heq h⟩⟩
  · have hpos := omega_four_two_pos hα hβ (h2γ_cond (by decide)) h2δ hbal
    exact ⟨hpos.le, fun h ↦ absurd h hpos.ne'⟩
  · obtain ⟨h0, heq⟩ := omega_k_one_nonneg (n := 5) (by decide) hα hβ hdiff
    exact ⟨h0, fun h ↦ ⟨rfl, heq h⟩⟩
  · have hpos := omega_five_two_pos hα hβ (h2γ_cond (by decide)) h2δ hbal
    exact ⟨hpos.le, fun h ↦ absurd h hpos.ne'⟩

/-- **Proposition 5.1** (`\label{prop:n-3-4-5}`, existence and lower bound):
For `3 ≤ n ≤ 5` and `1 ≤ k ≤ ⌊n/2⌋`, every balanced `(n, k; α, β, γ, δ)`-two-chunk cyclic
metric space admits a finite small-scale magnitude limit `L ≥ 1`. -/
theorem exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five {n k : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) :
    ∃ L : ℝ, 1 ≤ L ∧
      MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD) L := by
  obtain ⟨hΩ_nonneg, hΩ_zero⟩ :=
    twoChunkOmega_nonneg_of_le_five hn3 hn5 hk1 hkn hα hβ hγ hδ hD hbal
  rcases eq_or_lt_of_le hΩ_nonneg with h0 | hpos
  · obtain ⟨rfl, rfl, heq⟩ := hΩ_zero h0.symm
    exact ⟨1, le_rfl, hasSmallScaleMagnitudeLimit_one_of_k_one_eq hn3 hα hγ hδ hD hbal heq⟩
  · refine ⟨1 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ, ?_,
      hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero (by omega) hD hbal hpos.ne'⟩
    have : 0 ≤ ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ := by positivity
    linarith

/-- **Proposition 5.1** (`\label{prop:n-3-4-5}`, stated conditional bound):
For `3 ≤ n ≤ 5` and `1 ≤ k ≤ ⌊n/2⌋`, whenever a balanced `(n, k; α, β, γ, δ)`-two-chunk cyclic
metric space has small-scale magnitude limit `L`, we have `L ≥ 1`. -/
theorem one_le_of_hasSmallScaleMagnitudeLimit_of_le_five {n k : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) {L : ℝ}
    (hL : MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD) L) :
    1 ≤ L := by
  obtain ⟨L₀, hL₀_ge, hL₀⟩ :=
    exists_hasSmallScaleMagnitudeLimit_ge_one_of_le_five hn3 hn5 hk1 hkn hα hβ hγ hδ hD hbal
  rw [hL.unique hL₀]
  exact hL₀_ge

/-! ### 3. The case `n = 6` (Proposition 5.2) -/

private lemma omega_six_three_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h2g : max α β ≤ 2 * γ) (h2d : max α β ≤ 2 * δ) (hbal : IsBalanced 6 3 α β γ δ) :
    0 < twoChunkOmega 6 3 α β γ δ := by
  obtain ⟨hga, hgb, hda, hdb⟩ := unpack_two_chunk_upper h2g h2d
  rw [isBalanced_def] at hbal; norm_num at hbal
  rw [twoChunkOmega_def]; norm_num
  rcases le_total β α with hba | hab
  · have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (5 * β - α) / 6)
    nlinarith
  · have hη2 := sq_sub_le_of_abs_le
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |γ - δ| ≤ (5 * α - β) / 6)
    nlinarith

/-- **Proposition 5.2 (1)**:
For `n = 6` and `k = 1` or `k = 3`, every balanced `(6, k; α, β, γ, δ)`-two-chunk cyclic metric
space admits a small-scale magnitude limit `L ≥ 1` (so none has small-scale magnitude `< 1`). -/
theorem exists_hasSmallScaleMagnitudeLimit_ge_one_of_six_k_ne_two {k : ℕ} (hk : k = 1 ∨ k = 3)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hD : IsDistanceMatrix (twoChunkMatrix 6 k α β γ δ))
    (hbal : IsBalanced 6 k α β γ δ) :
    ∃ L : ℝ, 1 ≤ L ∧
      MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace 6 k α β γ δ hD) L := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ 6 / 2 := by omega
  obtain ⟨h2γ_cond, h2δ, _, hdiff⟩ :=
    (isDistanceMatrix_twoChunkMatrix_iff (by decide) hk1 hkn hα hβ hγ hδ).mp hD
  rcases hk with rfl | rfl
  · obtain ⟨h0, heq⟩ := omega_k_one_nonneg (n := 6) (by decide) hα hβ hdiff
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · obtain ⟨rfl, hη⟩ := heq hzero.symm
      exact ⟨1, le_rfl,
        hasSmallScaleMagnitudeLimit_one_of_k_one_eq (by decide) hα hγ hδ hD hbal hη⟩
    · refine ⟨1 + ((6 : ℕ) - 1 : ℝ) ^ 2 * (α - β) ^ 2 / twoChunkOmega 6 1 α β γ δ, ?_,
        hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero (by omega) hD hbal hpos.ne'⟩
      have : 0 ≤ ((6 : ℕ) - 1 : ℝ) ^ 2 * (α - β) ^ 2 / twoChunkOmega 6 1 α β γ δ := by positivity
      linarith
  · have hpos := omega_six_three_pos hα hβ (h2γ_cond (by decide)) h2δ hbal
    refine ⟨1 + ((6 : ℕ) - 1 : ℝ) ^ 2 * (α - β) ^ 2 / twoChunkOmega 6 3 α β γ δ, ?_,
      hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero
        (n := 6) (k := 3) (by decide) hD hbal hpos.ne'⟩
    have : 0 ≤ ((6 : ℕ) - 1 : ℝ) ^ 2 * (α - β) ^ 2 / twoChunkOmega 6 3 α β γ δ :=
      div_nonneg (by positivity) hpos.le
    linarith

/-- **Proposition 5.2 (1)** (`\label{prop:n-six}`, conditional form):
For `n = 6` and `k = 1` or `k = 3`, any finite small-scale magnitude limit `L` satisfies `1 ≤ L`. -/
theorem one_le_of_hasSmallScaleMagnitudeLimit_of_six_k_ne_two {k : ℕ} (hk : k = 1 ∨ k = 3)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hD : IsDistanceMatrix (twoChunkMatrix 6 k α β γ δ))
    (hbal : IsBalanced 6 k α β γ δ) {L : ℝ}
    (hL : MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace 6 k α β γ δ hD) L) :
    1 ≤ L := by
  obtain ⟨L₀, hL₀_ge, hL₀⟩ :=
    exists_hasSmallScaleMagnitudeLimit_ge_one_of_six_k_ne_two hk hα hβ hγ hδ hD hbal
  rw [hL.unique hL₀]
  exact hL₀_ge

private noncomputable def familySixZero (r : ℝ) : ℝ :=
  1 + 25 * (r - 1) ^ 2 / (10 * (r ^ 2 + 1))

private noncomputable def familySixOne (r : ℝ) : ℝ :=
  1 + 25 * (r - 1) ^ 2 / (4 * (2 * r ^ 2 + 5 * r - 10))

private lemma exists_six_two_of_Ioc_one_33_13 {R : ℝ} (hR1 : 1 < R) (hR2 : R ≤ 33 / 13) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix 6 2 α β γ δ)),
      IsBalanced 6 2 α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace 6 2 α β γ δ hD) R := by
  have hcont : ContinuousOn familySixZero (Icc 1 5) := by
    unfold familySixZero
    refine Continuous.continuousOn ?_
    refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity))
  have hL1 : familySixZero 1 = 1 := by simp [familySixZero]
  have hL5 : familySixZero 5 = 33 / 13 := by unfold familySixZero; norm_num
  have hmem : R ∈ Icc (familySixZero 1) (familySixZero 5) := ⟨by linarith, by linarith⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 5) hcont hmem
  have hr_ne1 : r ≠ 1 := by
    intro h1; rw [h1, hL1] at hr_eq; linarith
  have hr_gt1 : 1 < r := lt_of_le_of_ne hr_mem.1 hr_ne1.symm
  have hr_le5 : r ≤ 5 := hr_mem.2
  have hα : 0 < r := by linarith
  have hγ : 0 < 5 * (r + 1) / 12 := by linarith
  have hD : IsDistanceMatrix (twoChunkMatrix 6 2 r 1 (5 * (r + 1) / 12) (5 * (r + 1) / 12)) := by
    rw [isDistanceMatrix_twoChunkMatrix_iff (by decide) (by decide) (by decide)
      hα zero_lt_one hγ hγ]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    refine ⟨fun _ ↦ by linarith, by linarith, by linarith, ?_⟩
    simp only [sub_self, abs_zero, zero_le_one]
  have hbal : IsBalanced 6 2 r 1 (5 * (r + 1) / 12) (5 * (r + 1) / 12) := by
    rw [isBalanced_def]; norm_num; ring
  have hΩ : twoChunkOmega 6 2 r 1 (5 * (r + 1) / 12) (5 * (r + 1) / 12) = 10 * (r ^ 2 + 1) := by
    rw [twoChunkOmega_def]; norm_num
  have hΩ_ne : twoChunkOmega 6 2 r 1 (5 * (r + 1) / 12) (5 * (r + 1) / 12) ≠ 0 := by
    rw [hΩ]; positivity
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero (by omega) hD hbal hΩ_ne
  have hval : 1 + ((6 : ℕ) - 1 : ℝ) ^ 2 * (r - 1) ^ 2 /
      twoChunkOmega 6 2 r 1 (5 * (r + 1) / 12) (5 * (r + 1) / 12) = R := by
    rw [hΩ]
    convert hr_eq using 1
    unfold familySixZero
    norm_num
  rw [hval] at hlim
  exact ⟨r, 1, 5 * (r + 1) / 12, 5 * (r + 1) / 12, hα, zero_lt_one, hγ, hγ, hD, hbal, hlim⟩

private lemma quad_six_two_factor (r : ℝ) :
    2 * r ^ 2 + 5 * r - 10 =
      2 * (r - (Real.sqrt 105 - 5) / 4) * (r + (Real.sqrt 105 + 5) / 4) := by
  have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * hsq

private lemma root_six_two_bounds :
    1 < (Real.sqrt 105 - 5) / 4 ∧ (Real.sqrt 105 - 5) / 4 < 5 := by
  have h10 : 10 < Real.sqrt 105 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h11 : Real.sqrt 105 < 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma exists_six_two_of_familyOne_r {r : ℝ} (hr1 : 1 < r) (hr5 : r ≤ 5)
    (hquad : 2 * r ^ 2 + 5 * r - 10 ≠ 0) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix 6 2 α β γ δ)),
      IsBalanced 6 2 α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace 6 2 α β γ δ hD)
          (familySixOne r) := by
  have hα : 0 < r := by linarith
  have hγ : 0 < (r + 5) / 4 := by linarith
  have hδ : 0 < r / 2 := by linarith
  have hD : IsDistanceMatrix (twoChunkMatrix 6 2 r 1 ((r + 5) / 4) (r / 2)) := by
    rw [isDistanceMatrix_twoChunkMatrix_iff (by decide) (by decide) (by decide)
      hα zero_lt_one hγ hδ]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    refine ⟨fun _ ↦ by linarith, by linarith, by linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have hbal : IsBalanced 6 2 r 1 ((r + 5) / 4) (r / 2) := by
    rw [isBalanced_def]; norm_num; ring
  have hΩ : twoChunkOmega 6 2 r 1 ((r + 5) / 4) (r / 2) = 4 * (2 * r ^ 2 + 5 * r - 10) := by
    rw [twoChunkOmega_def]; norm_num; ring
  have hΩ_ne : twoChunkOmega 6 2 r 1 ((r + 5) / 4) (r / 2) ≠ 0 := by
    rw [hΩ]; exact mul_ne_zero four_ne_zero hquad
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero (by omega) hD hbal hΩ_ne
  have hval : 1 + ((6 : ℕ) - 1 : ℝ) ^ 2 * (r - 1) ^ 2 /
      twoChunkOmega 6 2 r 1 ((r + 5) / 4) (r / 2) = familySixOne r := by
    rw [hΩ]
    unfold familySixOne
    norm_num
  rw [hval] at hlim
  exact ⟨r, 1, (r + 5) / 4, r / 2, hα, zero_lt_one, hγ, hδ, hD, hbal, hlim⟩

/-- **Proposition 5.2 (2)**:
For `n = 6` and `k = 2`, every `R ∈ ℝ \ {1}` is realized as the small-scale magnitude limit of
a balanced `(6, 2; α, β, γ, δ)`-two-chunk cyclic metric space. -/
theorem exists_twoChunkSpace_six_two_limit_eq {R : ℝ} (hR : R ≠ 1) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix 6 2 α β γ δ)),
      IsBalanced 6 2 α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace 6 2 α β γ δ hD) R := by
  let r₀ := (Real.sqrt 105 - 5) / 4
  obtain ⟨hr₀_gt1, hr₀_lt5⟩ := root_six_two_bounds
  have hsqrt_pos : 0 < Real.sqrt 105 := by positivity
  rcases lt_trichotomy R 1 with hR_lt1 | rfl | hR_gt1
  · -- R < 1: use familySixOne on [1, r₀)
    have hcont : ContinuousOn familySixOne (Ico 1 r₀) := by
      unfold familySixOne
      refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro r hr hzero
      rw [quad_six_two_factor] at hzero
      have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith [hr.1]
      have h2 : r - r₀ < 0 := sub_neg.mpr hr.2
      have : 4 * (2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4)) < 0 := by nlinarith
      dsimp [r₀] at this
      linarith
    have hbot : Tendsto familySixOne (𝓝[<] r₀) atBot := by
      unfold familySixOne
      have hnum : Tendsto (fun r : ℝ ↦ 25 * (r - 1) ^ 2) (𝓝[<] r₀) (𝓝 (25 * (r₀ - 1) ^ 2)) :=
        ((by fun_prop : Continuous fun r : ℝ ↦ 25 * (r - 1) ^ 2).tendsto r₀).mono_left
          nhdsWithin_le_nhds
      have hnum_pos : 0 < 25 * (r₀ - 1) ^ 2 := by
        have : 0 < r₀ - 1 := sub_pos.mpr hr₀_gt1
        positivity
      have hden0 : Tendsto (fun r : ℝ ↦ 4 * (2 * r ^ 2 + 5 * r - 10)) (𝓝[<] r₀) (𝓝 0) := by
        have h0 : 4 * (2 * r₀ ^ 2 + 5 * r₀ - 10) = 0 := by
          rw [quad_six_two_factor]; dsimp [r₀]; ring
        have hc := (by fun_prop : Continuous fun r : ℝ ↦ 4 * (2 * r ^ 2 + 5 * r - 10)).tendsto r₀
        rw [h0] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hden_neg : ∀ᶠ r in 𝓝[<] r₀, 4 * (2 * r ^ 2 + 5 * r - 10) < 0 := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hr₀_gt1] with r (hr : r < r₀) hr1
        rw [quad_six_two_factor]
        have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith [hr1.1]
        have h2 : r - r₀ < 0 := sub_neg.mpr hr
        have : 4 * (2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4)) < 0 := by nlinarith
        dsimp [r₀] at this
        linarith
      exact tendsto_const_nhds.add_atBot (tendsto_pos_div_neg_atBot hnum_pos hnum hden0 hden_neg)
    have hL1 : familySixOne 1 = 1 := by simp [familySixOne]
    have hle_princ : 𝓝[<] r₀ ≤ 𝓟 (Ico 1 r₀) :=
      le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hr₀_gt1) Ioo_subset_Ico_self)
    have hev : familySixOne ≤ᶠ[𝓝[<] r₀] fun _ ↦ R := (tendsto_atBot.mp hbot) R
    obtain ⟨r, hr_mem, hr_eq⟩ := isPreconnected_Ico.intermediate_value₂_eventually₁
      ⟨le_rfl, hr₀_gt1⟩ hle_princ continuousOn_const hcont (by linarith [hL1]) hev
    have hr_ne1 : r ≠ 1 := by intro h1; rw [h1, hL1] at hr_eq; linarith
    have hr_gt1 : 1 < r := lt_of_le_of_ne hr_mem.1 hr_ne1.symm
    have hquad : 2 * r ^ 2 + 5 * r - 10 ≠ 0 := by
      rw [quad_six_two_factor]
      have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith
      have h2 : r - r₀ < 0 := sub_neg.mpr hr_mem.2
      have : 2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4) < 0 := by nlinarith
      dsimp [r₀] at this
      linarith
    obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hD, hbal, hlim⟩ :=
      exists_six_two_of_familyOne_r hr_gt1 (le_of_lt (lt_trans hr_mem.2 hr₀_lt5)) hquad
    rw [← hr_eq] at hlim
    exact ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hD, hbal, hlim⟩
  · exact absurd rfl hR
  · -- R > 1
    by_cases hR_le : R ≤ 33 / 13
    · exact exists_six_two_of_Ioc_one_33_13 hR_gt1 hR_le
    · push Not at hR_le
      have hcont : ContinuousOn familySixOne (Ioc r₀ 5) := by
        unfold familySixOne
        refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        intro r hr hzero
        rw [quad_six_two_factor] at hzero
        have hr_gt : (Real.sqrt 105 - 5) / 4 < r := hr.1
        have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith
        have h2 : 0 < r - r₀ := sub_pos.mpr hr.1
        have : 0 < 4 * (2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4)) := by nlinarith
        dsimp [r₀] at this
        linarith
      have htop : Tendsto familySixOne (𝓝[>] r₀) atTop := by
        unfold familySixOne
        have hnum : Tendsto (fun r : ℝ ↦ 25 * (r - 1) ^ 2) (𝓝[>] r₀) (𝓝 (25 * (r₀ - 1) ^ 2)) :=
          ((by fun_prop : Continuous fun r : ℝ ↦ 25 * (r - 1) ^ 2).tendsto r₀).mono_left
            nhdsWithin_le_nhds
        have hnum_pos : 0 < 25 * (r₀ - 1) ^ 2 := by
          have : 0 < r₀ - 1 := sub_pos.mpr hr₀_gt1
          positivity
        have hden0 : Tendsto (fun r : ℝ ↦ 4 * (2 * r ^ 2 + 5 * r - 10)) (𝓝[>] r₀) (𝓝 0) := by
          have h0 : 4 * (2 * r₀ ^ 2 + 5 * r₀ - 10) = 0 := by
            rw [quad_six_two_factor]; dsimp [r₀]; ring
          have hc := (by fun_prop : Continuous fun r : ℝ ↦ 4 * (2 * r ^ 2 + 5 * r - 10)).tendsto r₀
          rw [h0] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have hden_pos : ∀ᶠ r in 𝓝[>] r₀, 0 < 4 * (2 * r ^ 2 + 5 * r - 10) := by
          filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ < r)
          rw [quad_six_two_factor]
          have hr_gt : (Real.sqrt 105 - 5) / 4 < r := hr
          have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith
          have h2 : 0 < r - r₀ := sub_pos.mpr hr
          have : 0 < 4 * (2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4)) := by nlinarith
          dsimp [r₀] at this
          linarith
        exact tendsto_const_nhds.add_atTop (tendsto_pos_div_pos_atTop hnum_pos hnum hden0 hden_pos)
      have hL5 : familySixOne 5 = 33 / 13 := by unfold familySixOne; norm_num
      have hle_princ : 𝓝[>] r₀ ≤ 𝓟 (Ioc r₀ 5) :=
        le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr₀_lt5) Ioo_subset_Ioc_self)
      have hev : (fun _ ↦ R) ≤ᶠ[𝓝[>] r₀] familySixOne := (tendsto_atTop.mp htop) R
      obtain ⟨r, hr_mem, hr_eq⟩ := isPreconnected_Ioc.intermediate_value₂_eventually₁
        ⟨hr₀_lt5, le_rfl⟩ hle_princ hcont continuousOn_const (by linarith [hL5]) hev
      have hr_gt1 : 1 < r := lt_trans hr₀_gt1 hr_mem.1
      have hquad : 2 * r ^ 2 + 5 * r - 10 ≠ 0 := by
        rw [quad_six_two_factor]
        have hr_gt : (Real.sqrt 105 - 5) / 4 < r := hr_mem.1
        have h1 : 0 < r + (Real.sqrt 105 + 5) / 4 := by linarith
        have h2 : 0 < r - r₀ := sub_pos.mpr hr_mem.1
        have : 0 < 2 * (r - r₀) * (r + (Real.sqrt 105 + 5) / 4) := by nlinarith
        dsimp [r₀] at this
        linarith
      obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hD, hbal, hlim⟩ :=
        exists_six_two_of_familyOne_r hr_gt1 hr_mem.2 hquad
      rw [hr_eq] at hlim
      exact ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hD, hbal, hlim⟩

/-- **Proposition 5.2 (3)**:
There exists a twelve-point finite metric space `X` whose small-scale magnitude limit is
strictly less than `1`. -/
theorem exists_twelve_point_metricSpace_smallScaleLimit_lt_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (_ : DecidableEq X),
      Fintype.card X = 12 ∧ ∃ L : ℝ, L < 1 ∧ MagnitudeHomology.HasSmallScaleMagnitudeLimit X L := by
  obtain ⟨α, β, γ, δ, _, _, _, _, hD, _, hlim⟩ :=
    exists_twoChunkSpace_six_two_limit_eq (R := 0) zero_ne_one
  refine ⟨TwoChunkSpace 6 2 α β γ δ hD, inferInstance, inferInstance, inferInstance, ?_,
    0, zero_lt_one, hlim⟩
  simpa using card_twoChunkSpace (hD := hD)

/-! ### 4. The cases `n ≥ 7` (Proposition 5.3) -/

private lemma exists_theta_ge_seven {n k : ℕ} (hn : 7 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      2 * (k : ℝ) * θ < (n : ℝ) - 2 ∧
      ((n : ℝ) - 1) < (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 := by
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
  have h2k_le_n : 2 * (k : ℝ) ≤ (n : ℝ) := by
    have : 2 * k ≤ n := by omega
    exact_mod_cast this
  let m : ℝ := (n : ℝ) - 1
  let q : ℝ := (n : ℝ) - (k : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hq_ge : (n : ℝ) / 2 ≤ q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hkq_pos : 0 < (k : ℝ) * q := mul_pos hk_pos hq_pos
  have hm_lt_kq : m < (k : ℝ) * q := by
    have hcase : (k : ℝ) = 2 ∨ 2 < (k : ℝ) := (eq_or_lt_of_le hk_real).imp Eq.symm id
    dsimp [m, q]
    rcases hcase with hk_eq | hk_gt
    · rw [hk_eq]; linarith
    · nlinarith
  have hbound_sq : m / ((k : ℝ) * q) < ((n : ℝ) - 2) ^ 2 / (4 * (k : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ hkq_pos (by positivity)]
    have hk_le_q : (k : ℝ) ≤ q := by dsimp [q]; linarith
    have hn_sq : 4 * m < ((n : ℝ) - 2) ^ 2 := by dsimp [m]; nlinarith
    nlinarith
  have hsqrt_lt1 : Real.sqrt (m / ((k : ℝ) * q)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hkq_pos]
    exact hm_lt_kq
  have hsqrt_lt2 : Real.sqrt (m / ((k : ℝ) * q)) < ((n : ℝ) - 2) / (2 * (k : ℝ)) := by
    rw [Real.sqrt_lt' (by positivity)]
    convert hbound_sq using 1
    ring
  let b_up : ℝ := min 1 (((n : ℝ) - 2) / (2 * (k : ℝ)))
  let θ : ℝ := (Real.sqrt (m / ((k : ℝ) * q)) + b_up) / 2
  have hsqrt_lt_b : Real.sqrt (m / ((k : ℝ) * q)) < b_up := lt_min hsqrt_lt1 hsqrt_lt2
  have hθ_gt : Real.sqrt (m / ((k : ℝ) * q)) < θ := by dsimp [θ]; linarith
  have hθ_lt_b : θ < b_up := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_lt (Real.sqrt_nonneg _) hθ_gt
  have hθ_lt1 : θ < 1 := lt_of_lt_of_le hθ_lt_b (min_le_left _ _)
  have hθ_lt2 : θ < ((n : ℝ) - 2) / (2 * (k : ℝ)) := lt_of_lt_of_le hθ_lt_b (min_le_right _ _)
  refine ⟨θ, hθ_pos, hθ_lt1, ?_, ?_⟩
  · have := (lt_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp hθ_lt2
    linarith
  · have hsq : m / ((k : ℝ) * q) < θ ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hm_pos.le hkq_pos.le)]
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hθ_pos]
        exact hθ_gt)
    have hmul := (div_lt_iff₀ hkq_pos).mp hsq
    dsimp [m, q] at hmul ⊢
    linarith

private lemma valid_ge_seven_of_r_h {n k : ℕ} (hn : 7 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n / 2)
    {θ r h : ℝ} (hθ1 : θ < 1) (hr1 : 1 < r)
    (hr_small : r - 1 < (n : ℝ) - 2 - 2 * (k : ℝ) * θ)
    (hh0 : 0 ≤ h) (hhθ : h ≤ θ) :
    let δ := ((n : ℝ) - 1) * (r + 1) / (2 * (n : ℝ)) - (k : ℝ) / (n : ℝ) * h
    let γ := δ + h
    0 < r ∧ 0 < (1 : ℝ) ∧ 0 < γ ∧ 0 < δ ∧
      IsDistanceMatrix (twoChunkMatrix n k r 1 γ δ) ∧
      IsBalanced n k r 1 γ δ ∧
      twoChunkOmega n k r 1 γ δ =
        2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 := by
  intro δ γ
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2δ_gt_r : r < 2 * δ := by
    dsimp [δ]
    rw [show 2 * (((n : ℝ) - 1) * (r + 1) / (2 * (n : ℝ)) - (k : ℝ) / (n : ℝ) * h) =
        (((n : ℝ) - 1) * (r + 1) - 2 * (k : ℝ) * h) / (n : ℝ) by field_simp [hn_pos.ne']]
    rw [lt_div_iff₀ hn_pos]
    have : 2 * (k : ℝ) * h ≤ 2 * (k : ℝ) * θ := by nlinarith
    nlinarith
  have hδ_pos : 0 < δ := by linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hD : IsDistanceMatrix (twoChunkMatrix n k r 1 γ δ) := by
    rw [isDistanceMatrix_twoChunkMatrix_iff (by omega) (by omega) hkn
      (by linarith : 0 < r) zero_lt_one hγ_pos hδ_pos]
    rw [max_eq_left hr1.le, min_eq_right hr1.le]
    refine ⟨fun _ ↦ by dsimp [γ]; linarith, h2δ_gt_r.le, by dsimp [γ]; linarith, ?_⟩
    dsimp [γ]
    rw [show δ + h - δ = h by ring, abs_of_nonneg hh0]
    linarith
  have hbal : IsBalanced n k r 1 γ δ := by
    rw [isBalanced_def]; dsimp [γ, δ]
    field_simp [hn_pos.ne']
    ring
  have hΩ : twoChunkOmega n k r 1 γ δ =
      2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 := by
    rw [twoChunkOmega_def]; dsimp [γ, δ]
    ring
  exact ⟨by linarith, zero_lt_one, hγ_pos, hδ_pos, hD, hbal, hΩ⟩

private lemma exists_ge_seven_of_lt_one {n k : ℕ} (hn : 7 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k ≤ n / 2) {R : ℝ} (hR_lt1 : R < 1) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)),
      IsBalanced n k α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD) R := by
  have hk_le : k ≤ n := by omega
  obtain ⟨θ, hθ_pos, hθ_lt1, h2kθ_lt, hm_lt_kqθ2⟩ := exists_theta_ge_seven hn hk2 hkn
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : k < n := by omega
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr this
    linarith
  have hkq_pos : 0 < (k : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_pos hk_pos hq_pos
  have hgap1_pos : 0 < (n : ℝ) - 2 - 2 * (k : ℝ) * θ := sub_pos.mpr h2kθ_lt
  have hgap2_pos : 0 < (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1) :=
    sub_pos.mpr hm_lt_kqθ2
  have hgap2_double : 0 < 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - 2 * ((n : ℝ) - 1) := by
    linarith
  let ε₁ : ℝ := min (((n : ℝ) - 2 - 2 * (k : ℝ) * θ) / 2)
    (min (1 / 2) (((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) / (8 * ((n : ℝ) - 1))))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε₁_le1 : ε₁ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₁_le2 : ε₁ ≤ ((n : ℝ) - 2 - 2 * (k : ℝ) * θ) / 2 := min_le_left _ _
  have hε₁_le3 : ε₁ ≤ ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) /
      (8 * ((n : ℝ) - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  clear_value ε₁
  let ε₂ : ℝ := (1 - R) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - 2 * ((n : ℝ) - 1)) /
    (2 * ((n : ℝ) - 1) ^ 2)
  have hε₂_pos : 0 < ε₂ := by
    have : 0 < 1 - R := sub_pos.mpr hR_lt1
    positivity
  have hε₂_eq : ε₂ * (2 * ((n : ℝ) - 1) ^ 2) =
      (1 - R) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - 2 * ((n : ℝ) - 1)) := by
    dsimp [ε₂]; field_simp [hm_pos.ne']
  let d : ℝ := min (ε₁ / 2) (Real.sqrt ε₂ / 2)
  have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
  have hd_le_ε₁ : d ≤ ε₁ / 2 := min_le_left _ _
  have hd_lt1 : d < 1 / 2 := by linarith
  have hd_small1 : d < (n : ℝ) - 2 - 2 * (k : ℝ) * θ := by linarith
  have hd_small2 : d < ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) /
      (8 * ((n : ℝ) - 1)) := by linarith
  have hd_sq : d ^ 2 < ε₂ := by
    have h1 : d ≤ Real.sqrt ε₂ / 2 := min_le_right _ _
    have h2 : d < Real.sqrt ε₂ := by linarith [Real.sqrt_pos.mpr hε₂_pos]
    rw [← Real.sq_sqrt hε₂_pos.le]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hd_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h2)
  clear_value ε₂ d
  let r : ℝ := 1 + d
  have hr_sub : r - 1 = d := by dsimp [r]; ring
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2_sub : r ^ 2 + 1 - 2 < 3 * d := by dsimp [r]; nlinarith
  clear_value r
  have hmul_gap : 8 * ((n : ℝ) - 1) * d <
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1) := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 8 * ((n : ℝ) - 1))).mp hd_small2]
  have hden_θ_neg : 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 <
      -(2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - 2 * ((n : ℝ) - 1)) := by
    nlinarith
  let h₀ : ℝ := Real.sqrt (((n : ℝ) - 1) * (r ^ 2 + 1) / (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (by positivity)
  have hh₀_lt_θ : h₀ < θ := by
    rw [Real.sqrt_lt' hθ_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hden_factor : ∀ h : ℝ,
      2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 =
        4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (h₀ - h) * (h₀ + h) := by
    intro h
    have hsq : h₀ ^ 2 = ((n : ℝ) - 1) * (r ^ 2 + 1) / (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
      Real.sq_sqrt (by positivity)
    have hsq' : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h₀ ^ 2 = 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) := by
      rw [hsq]; field_simp [hkq_pos.ne']; ring
    linear_combination -hsq'
  clear_value h₀
  let Lr : ℝ → ℝ := fun h ↦ 1 + ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 /
    (2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2)
  have hcont : ContinuousOn Lr (Ioc h₀ θ) := by
    dsimp [Lr]
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro h hh hzero
    rw [hden_factor] at hzero
    have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
    have h2 : h₀ - h < 0 := sub_neg.mpr hh.1
    have h3 : 0 < h₀ + h := by linarith [hh.1]
    have h4 : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (h₀ - h) * (h₀ + h) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    linarith
  have hbot : Tendsto Lr (𝓝[>] h₀) atBot := by
    dsimp [Lr]
    have hnum_pos : 0 < ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 := by
      have : 0 < r - 1 := sub_pos.mpr hr1; positivity
    have hden0 : Tendsto
        (fun h : ℝ ↦ 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2)
        (𝓝[>] h₀) (𝓝 0) := by
      have h0 :
          2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h₀ ^ 2 = 0 := by
        rw [hden_factor]; ring
      have hc := (by fun_prop : Continuous fun h : ℝ ↦
        2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2).tendsto h₀
      rw [h0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hden_neg : ∀ᶠ h in 𝓝[>] h₀,
        2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 < 0 := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h₀ < h)
      rw [hden_factor]
      have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
      have h2 : h₀ - h < 0 := sub_neg.mpr hh
      have h3 : 0 < h₀ + h := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    exact tendsto_const_nhds.add_atBot
      (tendsto_pos_div_neg_atBot hnum_pos tendsto_const_nhds hden0 hden_neg)
  have hLr_θ : R < Lr θ := by
    dsimp [Lr]
    have h1 : d ^ 2 * (2 * ((n : ℝ) - 1) ^ 2) < ε₂ * (2 * ((n : ℝ) - 1) ^ 2) :=
      mul_lt_mul_of_pos_right hd_sq (by positivity)
    have hnum_lt : ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 <
        (1 - R) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - 2 * ((n : ℝ) - 1)) := by
      rw [hr_sub]
      have hd2_nonneg : 0 ≤ d ^ 2 := sq_nonneg d
      have hm2_pos : 0 < ((n : ℝ) - 1) ^ 2 := by positivity
      nlinarith
    have hden_neg' : 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) -
        4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 < 0 := by linarith
    have hdiv_gt : -(1 - R) < ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 /
        (2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2) := by
      rw [lt_div_iff_of_neg hden_neg']
      have hR1_pos : 0 < 1 - R := sub_pos.mpr hR_lt1
      nlinarith
    linarith
  have hle_princ : 𝓝[>] h₀ ≤ 𝓟 (Ioc h₀ θ) :=
    le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hh₀_lt_θ) Ioo_subset_Ioc_self)
  have hev : Lr ≤ᶠ[𝓝[>] h₀] fun _ ↦ R := (tendsto_atBot.mp hbot) R
  obtain ⟨h, hh_mem, hh_eq⟩ := isPreconnected_Ioc.intermediate_value₂_eventually₁
    ⟨hh₀_lt_θ, le_rfl⟩ hle_princ continuousOn_const hcont hLr_θ.le hev
  let δ : ℝ := ((n : ℝ) - 1) * (r + 1) / (2 * (n : ℝ)) - (k : ℝ) / (n : ℝ) * h
  let γ : ℝ := δ + h
  obtain ⟨hr_pos, hone_pos, hγ_pos, hδ_pos, hD, hbal, hΩ⟩ :=
    valid_ge_seven_of_r_h hn hk2 hkn hθ_lt1 hr1 (by linarith)
      (le_of_lt (lt_trans hh₀_pos hh_mem.1)) hh_mem.2
  have hΩ_ne : twoChunkOmega n k r 1 γ δ ≠ 0 := by
    rw [hΩ, hden_factor]
    have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
    have h2 : h₀ - h < 0 := sub_neg.mpr hh_mem.1
    have h3 : 0 < h₀ + h := by linarith [hh_mem.1]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3).ne
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero hk_le hD hbal hΩ_ne
  have hval : 1 + ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 / twoChunkOmega n k r 1 γ δ = R := by
    rw [hΩ]; dsimp [Lr] at hh_eq; exact hh_eq.symm
  rw [hval] at hlim
  exact ⟨r, 1, γ, δ, hr_pos, hone_pos, hγ_pos, hδ_pos, hD, hbal, hlim⟩

private lemma exists_ge_seven_of_gt_one {n k : ℕ} (hn : 7 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k ≤ n / 2) {R : ℝ} (hR_gt1 : 1 < R) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)),
      IsBalanced n k α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD) R := by
  have hk_le : k ≤ n := by omega
  obtain ⟨θ, hθ_pos, hθ_lt1, h2kθ_lt, hm_lt_kqθ2⟩ := exists_theta_ge_seven hn hk2 hkn
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : k < n := by omega
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr this
    linarith
  have hkq_pos : 0 < (k : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_pos hk_pos hq_pos
  have hgap1_pos : 0 < (n : ℝ) - 2 - 2 * (k : ℝ) * θ := sub_pos.mpr h2kθ_lt
  have hgap2_pos : 0 < (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1) :=
    sub_pos.mpr hm_lt_kqθ2
  let ε₁ : ℝ := min (((n : ℝ) - 2 - 2 * (k : ℝ) * θ) / 2)
    (min (1 / 2) (((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) / (8 * ((n : ℝ) - 1))))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε₁_le1 : ε₁ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₁_le2 : ε₁ ≤ ((n : ℝ) - 2 - 2 * (k : ℝ) * θ) / 2 := min_le_left _ _
  have hε₁_le3 : ε₁ ≤ ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) /
      (8 * ((n : ℝ) - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  clear_value ε₁
  let ε₂ : ℝ := 2 * (R - 1) / ((n : ℝ) - 1)
  have hε₂_pos : 0 < ε₂ := by
    have : 0 < R - 1 := sub_pos.mpr hR_gt1
    positivity
  have hε₂_eq : ε₂ * ((n : ℝ) - 1) = 2 * (R - 1) := by
    dsimp [ε₂]; field_simp [hm_pos.ne']
  let d : ℝ := min (ε₁ / 2) (Real.sqrt ε₂ / 2)
  have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
  have hd_le_ε₁ : d ≤ ε₁ / 2 := min_le_left _ _
  have hd_lt1 : d < 1 / 2 := by linarith
  have hd_small1 : d < (n : ℝ) - 2 - 2 * (k : ℝ) * θ := by linarith
  have hd_small2 : d < ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1)) /
      (8 * ((n : ℝ) - 1)) := by linarith
  have hd_sq : d ^ 2 < ε₂ := by
    have h1 : d ≤ Real.sqrt ε₂ / 2 := min_le_right _ _
    have h2 : d < Real.sqrt ε₂ := by linarith [Real.sqrt_pos.mpr hε₂_pos]
    rw [← Real.sq_sqrt hε₂_pos.le]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hd_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h2)
  clear_value ε₂ d
  let r : ℝ := 1 + d
  have hr_sub : r - 1 = d := by dsimp [r]; ring
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2_sub : r ^ 2 + 1 - 2 < 3 * d := by dsimp [r]; nlinarith
  clear_value r
  have hmul_gap : 8 * ((n : ℝ) - 1) * d <
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 - ((n : ℝ) - 1) := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 8 * ((n : ℝ) - 1))).mp hd_small2]
  have hden_θ_neg :
      2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * θ ^ 2 < 0 := by
    nlinarith
  let h₀ : ℝ := Real.sqrt (((n : ℝ) - 1) * (r ^ 2 + 1) / (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (by positivity)
  have hh₀_lt_θ : h₀ < θ := by
    rw [Real.sqrt_lt' hθ_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hden_factor : ∀ h : ℝ,
      2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 =
        4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (h₀ - h) * (h₀ + h) := by
    intro h
    have hsq : h₀ ^ 2 = ((n : ℝ) - 1) * (r ^ 2 + 1) / (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
      Real.sq_sqrt (by positivity)
    have hsq' : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h₀ ^ 2 = 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) := by
      rw [hsq]; field_simp [hkq_pos.ne']; ring
    linear_combination -hsq'
  clear_value h₀
  let Lr : ℝ → ℝ := fun h ↦ 1 + ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 /
    (2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2)
  have hcont : ContinuousOn Lr (Ico 0 h₀) := by
    dsimp [Lr]
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro h hh hzero
    rw [hden_factor] at hzero
    have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
    have h2 : 0 < h₀ - h := sub_pos.mpr hh.2
    have h3 : 0 < h₀ + h := by linarith [hh.1]
    have h4 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (h₀ - h) * (h₀ + h) :=
      mul_pos (mul_pos h1 h2) h3
    linarith
  have htop : Tendsto Lr (𝓝[<] h₀) atTop := by
    dsimp [Lr]
    have hnum_pos : 0 < ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 := by
      have : 0 < r - 1 := sub_pos.mpr hr1; positivity
    have hden0 : Tendsto
        (fun h : ℝ ↦ 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2)
        (𝓝[<] h₀) (𝓝 0) := by
      have h0 :
          2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h₀ ^ 2 = 0 := by
        rw [hden_factor]; ring
      have hc := (by fun_prop : Continuous fun h : ℝ ↦
        2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2).tendsto h₀
      rw [h0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hden_pos : ∀ᶠ h in 𝓝[<] h₀,
        0 < 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * h ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hh₀_pos] with h (hh : h < h₀) hh0
      rw [hden_factor]
      have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
      have h2 : 0 < h₀ - h := sub_pos.mpr hh
      have h3 : 0 < h₀ + h := by linarith [hh0.1]
      exact mul_pos (mul_pos h1 h2) h3
    exact tendsto_const_nhds.add_atTop
      (tendsto_pos_div_pos_atTop hnum_pos tendsto_const_nhds hden0 hden_pos)
  have hLr_0 : Lr 0 < R := by
    dsimp [Lr]
    have h1 : d ^ 2 * ((n : ℝ) - 1) < ε₂ * ((n : ℝ) - 1) :=
      mul_lt_mul_of_pos_right hd_sq hm_pos
    have hnum_lt : ((n : ℝ) - 1) * (r - 1) ^ 2 < 2 * (R - 1) := by
      rw [hr_sub]; linarith
    have hden_pos0 : 0 < 2 * ((n : ℝ) - 1) * (r ^ 2 + 1) -
        4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * 0 ^ 2 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      positivity
    have hdiv_lt : ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 /
        (2 * ((n : ℝ) - 1) * (r ^ 2 + 1) - 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * 0 ^ 2) <
        R - 1 := by
      rw [div_lt_iff₀ hden_pos0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      have hR1_pos : 0 < R - 1 := sub_pos.mpr hR_gt1
      have hr2_gt : 2 < r ^ 2 + 1 := by nlinarith
      have hs1 : ((n : ℝ) - 1) * (((n : ℝ) - 1) * (r - 1) ^ 2) <
          ((n : ℝ) - 1) * (2 * (R - 1)) := mul_lt_mul_of_pos_left hnum_lt hm_pos
      have hs2 : 2 * (((n : ℝ) - 1) * (R - 1)) <
          (r ^ 2 + 1) * (((n : ℝ) - 1) * (R - 1)) :=
        mul_lt_mul_of_pos_right hr2_gt (mul_pos hm_pos hR1_pos)
      have hs3 : ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 < 2 * (((n : ℝ) - 1) * (R - 1)) := by
        linear_combination hs1
      have hs4 : 2 * (((n : ℝ) - 1) * (R - 1)) < (R - 1) * (2 * ((n : ℝ) - 1) * (r ^ 2 + 1)) := by
        have hpos : 0 < (r ^ 2 + 1) * (((n : ℝ) - 1) * (R - 1)) := by positivity
        linarith [show (R - 1) * (2 * ((n : ℝ) - 1) * (r ^ 2 + 1)) =
          2 * ((r ^ 2 + 1) * (((n : ℝ) - 1) * (R - 1))) by ring]
      exact lt_trans hs3 hs4
    linarith
  have hle_princ : 𝓝[<] h₀ ≤ 𝓟 (Ico 0 h₀) :=
    le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hh₀_pos) Ioo_subset_Ico_self)
  have hev : (fun _ ↦ R) ≤ᶠ[𝓝[<] h₀] Lr := (tendsto_atTop.mp htop) R
  obtain ⟨h, hh_mem, hh_eq⟩ := isPreconnected_Ico.intermediate_value₂_eventually₁
    ⟨le_rfl, hh₀_pos⟩ hle_princ hcont continuousOn_const hLr_0.le hev
  let δ : ℝ := ((n : ℝ) - 1) * (r + 1) / (2 * (n : ℝ)) - (k : ℝ) / (n : ℝ) * h
  let γ : ℝ := δ + h
  obtain ⟨hr_pos, hone_pos, hγ_pos, hδ_pos, hD, hbal, hΩ⟩ :=
    valid_ge_seven_of_r_h hn hk2 hkn hθ_lt1 hr1 (by linarith)
      hh_mem.1 (le_of_lt (lt_trans hh_mem.2 hh₀_lt_θ))
  have hΩ_ne : twoChunkOmega n k r 1 γ δ ≠ 0 := by
    rw [hΩ, hden_factor]
    have h1 : 0 < 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by positivity
    have h2 : 0 < h₀ - h := sub_pos.mpr hh_mem.2
    have h3 : 0 < h₀ + h := by linarith [hh_mem.1]
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero hk_le hD hbal hΩ_ne
  have hval : 1 + ((n : ℝ) - 1) ^ 2 * (r - 1) ^ 2 / twoChunkOmega n k r 1 γ δ = R := by
    rw [hΩ]; dsimp [Lr] at hh_eq; exact hh_eq
  rw [hval] at hlim
  exact ⟨r, 1, γ, δ, hr_pos, hone_pos, hγ_pos, hδ_pos, hD, hbal, hlim⟩

/-- **Proposition 5.3**:
For every `n ≥ 7`, `2 ≤ k ≤ ⌊n/2⌋`, and `R ∈ ℝ \ {1}`, there exists a balanced
`(n, k; α, β, γ, δ)`-two-chunk cyclic metric space whose small-scale magnitude limit is `R`. -/
theorem exists_twoChunkSpace_ge_seven_limit_eq {n k : ℕ} (hn : 7 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k ≤ n / 2) {R : ℝ} (hR : R ≠ 1) :
    ∃ (α β γ δ : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : 0 < γ) (_ : 0 < δ)
      (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)),
      IsBalanced n k α β γ δ ∧
        MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD) R := by
  rcases lt_trichotomy R 1 with hR_lt1 | rfl | hR_gt1
  · exact exists_ge_seven_of_lt_one hn hk2 hkn hR_lt1
  · exact absurd rfl hR
  · exact exists_ge_seven_of_gt_one hn hk2 hkn hR_gt1

end Papers.arxiv_2606_00707
