module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.HausdorffYoung

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Sequences
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Compactness of Walsh Multiplier Operators

This module formalizes Section 3 (`\label{sec:compact}`) of `arXiv:2602.22844` on compactness of
multiplier operators in the Walsh system:
1. **Unconditional necessity `(i) ⇒ (ii)` of `\label{thm:compactLp}`**: any compact Walsh
   multiplier `T : L^p[0, 1] →L[ℂ] L^p[0, 1]` (`1 ≤ p ≤ ∞`) satisfies `a_n → 0`.
2. **Exact Hilbert-space equivalence (`p = 2`)**: `T : L^2[0, 1] →L[ℂ] L^2[0, 1]` is compact if
   and only if `a_n → 0`.
3. **Repaired `1 < p < ∞` sufficiency criteria**: finite-rank truncation norm convergence,
   contractivity of dyadic Walsh partial sums `S_{2^k}` on all `L^p[0, 1]` (`1 ≤ p ≤ ∞`), and
   Riesz–Thorin outer-exponent compactness criteria (`1 ≤ r < p < 2` and `2 < p < r < ∞`).
4. **Exact `L^p → L^2` compactness criterion (`\label{thm:compactLpL2}`)**: for `2 ≤ p < ∞`,
   a bounded Walsh multiplier `T : L^p[0, 1] →L[ℂ] L^2[0, 1]` is compact if and only if `a_n → 0`.

## Main declarations

* `Papers.«arxiv-2602.22844».IsWalshMultiplier.tendsto_zero_of_isCompactOperator`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.tendsto_zero_of_isCompactOperator_top`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.tendsto_zero_of_isCompactOperator_ennreal`:
  necessity `IsCompactOperator T → Tendsto a atTop (𝓝 0)` for `1 ≤ p ≤ ∞`.
* `Papers.«arxiv-2602.22844».isCompactOperator_iff_tendsto_zero_two`: exact equivalence at `p = 2`.
* `Papers.«arxiv-2602.22844».isCompactOperator_of_tendsto_walshMultiplierTrunc`,
  `Papers.«arxiv-2602.22844».walshPartialSumPow`,
  `Papers.«arxiv-2602.22844».coeFn_walshPartialSumPow`,
  `Papers.«arxiv-2602.22844».norm_walshPartialSumPow_le_one`,
  `Papers.«arxiv-2602.22844».isCompactOperator_of_isWalshMultiplier_outer_lt_two`,
  `Papers.«arxiv-2602.22844».isCompactOperator_of_isWalshMultiplier_outer_gt_two`: repaired
  sufficiency criteria for `1 < p < ∞` via dyadic conditional expectations and Riesz–Thorin
  interpolation.
* `Papers.«arxiv-2602.22844».IsWalshMultiplier.tendsto_zero_of_isCompactOperator_lp_to_l2`,
  `Papers.«arxiv-2602.22844».isCompactOperator_iff_tendsto_zero_lp_to_l2`: exact `L^p → L^2`
  compactness characterization (`\label{thm:compactLpL2}`).

## Source correspondence

Formalizes Section 3 (`\label{sec:compact}`, `\label{thm:compactLp}`, `\label{thm:compactLpL2}`)
of `Compactness_Walsh_System.tex` (`arXiv:2602.22844v1`).

In `\label{thm:compactLp}`, the sufficiency direction `(ii) ⇒ (i)` relies on the synthesis estimate
`\label{lem:synthesis}` with swapped conjugate exponent and does not hold unconditionally for
`p ∈ (1, ∞) \ {2}` (disproved in `CompactnessErrata.lean` and documented in
`README.md#formalization-notes`). In `(i) ⇒ (ii)`, the unit-phase normalization `u_k` is written
`a_{n_k} / |a_{n_k}|` in TeX line 478 instead of `|a_{n_k}| / a_{n_k}` (or
`\overline{a_{n_k}} / |a_{n_k}|`) needed for `T_a(u_k W_{n_k}) = |a_{n_k}| W_{n_k}`. In
`\label{thm:compactLpL2}`, the proof of sufficiency assumes `f ∈ L^p` has identical Walsh
coefficients in `L^2` and applies to `2 ≤ p ≤ ∞` (necessity holds for all `1 ≤ p ≤ ∞`, and the
equivalence holds for `2 ≤ p ≤ ∞` when `T` factors through `L^2`, and unconditionally for
`2 ≤ p < ∞` by `L^p`-density of finite Walsh combinations).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_22844

section Necessity

private theorem exists_strictMono_norm_ge_of_not_tendsto_zero {a : ℕ → ℂ}
    (ha : ¬ Tendsto a atTop (𝓝 0)) :
    ∃ ε > 0, ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ, ε ≤ ‖a (n k)‖ := by
  rw [Metric.tendsto_atTop] at ha
  push Not at ha
  obtain ⟨ε, hε, hN⟩ := ha
  have hex : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ε ≤ ‖a m‖ := fun N ↦ by
    obtain ⟨m, hmN, hdist⟩ := hN N
    rw [dist_zero_right] at hdist
    exact ⟨m, hmN, hdist⟩
  classical
  let step : ℕ → ℕ := fun N ↦ Classical.choose (hex N)
  have hstep_ge : ∀ N : ℕ, N ≤ step N := fun N ↦ (Classical.choose_spec (hex N)).1
  have hstep_norm : ∀ N : ℕ, ε ≤ ‖a (step N)‖ := fun N ↦ (Classical.choose_spec (hex N)).2
  let n : ℕ → ℕ := fun k ↦ Nat.recOn k (step 0) (fun _ prev ↦ step (prev + 1))
  have hn_succ : ∀ k : ℕ, n k < n (k + 1) := fun k ↦
    Nat.lt_of_succ_le (hstep_ge (n k + 1))
  have hn_norm : ∀ k : ℕ, ε ≤ ‖a (n k)‖ := fun k ↦ by
    cases k with
    | zero => exact hstep_norm 0
    | succ k => exact hstep_norm (n k + 1)
  exact ⟨ε, hε, n, strictMono_nat_of_lt_succ hn_succ, hn_norm⟩

private theorem not_isCompactOperator_of_unit_witness {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume)
    (f : ℕ → Lp ℂ p unitIntervalVolume) (hf : ∀ k : ℕ, ‖f k‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ k j : ℕ, k ≠ j → δ ≤ ‖T (f k) - T (f j)‖) :
    ¬ IsCompactOperator T := by
  intro hcomp
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hmem : ∀ k : ℕ, T (f k) ∈ closure (T '' Metric.closedBall 0 1) := fun k ↦ by
    refine subset_closure ⟨f k, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hf k
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hmem
  have hcauchy : CauchySeq (fun m ↦ T (f (φ m))) := hφ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt : dist (T (f (φ N))) (T (f (φ (N + 1)))) < δ :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  exact not_le_of_gt hlt (hsep (φ N) (φ (N + 1)) hne)

private theorem measure_walshC_ne {n m : ℕ} (hnm : n ≠ m) :
    unitIntervalVolume {x : ℝ | walshFun n x ≠ walshFun m x} ≠ 0 := by
  intro hnull
  have hae_eq : walshC n =ᵐ[unitIntervalVolume] walshC m := by
    have hae : ∀ᵐ x ∂unitIntervalVolume, walshFun n x = walshFun m x := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with x hx
    rw [walshC_def, walshC_def, hx]
  have h1 : walshCoeff (walshC n) n = 1 := by simp
  have h0 : walshCoeff (walshC m) n = 0 := by simp [hnm.symm]
  have heq := walshCoeff_congr_ae hae_eq n
  rw [h1, h0] at heq
  exact one_ne_zero heq

/-- **Necessity `(i) ⇒ (ii)` of `\label{thm:compactLp}` (`1 ≤ p < ∞`)**: if a bounded Walsh
multiplier `T` on `L^p[0, 1]` is compact, then its symbol tends to `0`. -/
theorem IsWalshMultiplier.tendsto_zero_of_isCompactOperator {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {a : ℕ → ℂ}
    {T : Lp ℂ (ENNReal.ofReal p) unitIntervalVolume →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (hcomp : IsCompactOperator T) :
    Tendsto a atTop (𝓝 0) := by
  by_contra ha
  obtain ⟨ε, hε, n, hn_mono, hn_ge⟩ := exists_strictMono_norm_ge_of_not_tendsto_zero ha
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let u : ℕ → ℂ := fun k ↦ ((‖a (n k)‖ : ℝ) : ℂ) / a (n k)
  let f : ℕ → Lp ℂ (ENNReal.ofReal p) unitIntervalVolume :=
    fun k ↦ u k • walshLp (ENNReal.ofReal p) (n k)
  have han_pos : ∀ k : ℕ, 0 < ‖a (n k)‖ := fun k ↦ hε.trans_le (hn_ge k)
  have han_ne : ∀ k : ℕ, a (n k) ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (han_pos k).ne'
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k ↦ by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (han_pos k).ne']
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ by
    dsimp only [f]
    rw [norm_smul, hu_norm k, norm_walshLp, mul_one]
  have hTf : ∀ k : ℕ, T (f k) =
      ((‖a (n k)‖ : ℝ) : ℂ) • walshLp (ENNReal.ofReal p) (n k) := fun k ↦ by
    dsimp only [f, u]
    rw [map_smul, hT.apply_walshLp (n k), smul_smul, div_mul_cancel₀ _ (han_ne k)]
  have hsep : ∀ k j : ℕ, k ≠ j →
      (2 : ℝ) ^ (1 - 1 / p) * ε ≤ ‖T (f k) - T (f j)‖ := fun k j hkj ↦ by
    have hnkj : n k ≠ n j := hn_mono.injective.ne hkj
    have hpow := norm_rpow_smul_walshLp_sub hp hnkj (norm_nonneg (a (n k)))
      (norm_nonneg (a (n j)))
    rw [← hTf k, ← hTf j] at hpow
    have hsum_ge : 2 * ε ≤ ‖a (n k)‖ + ‖a (n j)‖ := by linarith [hn_ge k, hn_ge j]
    have hrpow_ge : (1 / 2 : ℝ) * (2 * ε) ^ p ≤ ‖T (f k) - T (f j)‖ ^ p := by
      rw [hpow]
      have hnn : 0 ≤ (1 / 2 : ℝ) * |‖a (n k)‖ - ‖a (n j)‖| ^ p := by positivity
      have hmono : (2 * ε) ^ p ≤ (‖a (n k)‖ + ‖a (n j)‖) ^ p :=
        Real.rpow_le_rpow (by positivity) hsum_ge hp0.le
      linarith
    have hlhs : ((1 / 2 : ℝ) * (2 * ε) ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 - 1 / p) * ε := by
      have heps : (ε ^ p) ^ (1 / p) = ε := by
        rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      have htwo : ((1 / 2 : ℝ) * (2 : ℝ) ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 - 1 / p) := by
        have hbase : (1 / 2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) := by
          rw [Real.rpow_sub two_pos, Real.rpow_one]
          ring
        rw [hbase, ← Real.rpow_mul zero_le_two]
        congr 1
        field_simp [hp0.ne']
      rw [Real.mul_rpow zero_le_two hε.le, ← mul_assoc,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le p), htwo, heps]
    have hrhs : (‖T (f k) - T (f j)‖ ^ p) ^ (1 / p) = ‖T (f k) - T (f j)‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [← hlhs, ← hrhs]
    exact Real.rpow_le_rpow (by positivity) hrpow_ge (one_div_pos.mpr hp0).le
  have hδ : 0 < (2 : ℝ) ^ (1 - 1 / p) * ε := mul_pos (Real.rpow_pos_of_pos two_pos _) hε
  exact not_isCompactOperator_of_unit_witness T f hf_norm hδ hsep hcomp

/-- **Necessity at `p = ∞`**: if a bounded Walsh multiplier `T` on `L^∞[0, 1]` is compact, then
its symbol tends to `0`. -/
theorem IsWalshMultiplier.tendsto_zero_of_isCompactOperator_top {a : ℕ → ℂ}
    {T : Lp ℂ ∞ unitIntervalVolume →L[ℂ] Lp ℂ ∞ unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (hcomp : IsCompactOperator T) :
    Tendsto a atTop (𝓝 0) := by
  by_contra ha
  obtain ⟨ε, hε, n, hn_mono, hn_ge⟩ := exists_strictMono_norm_ge_of_not_tendsto_zero ha
  let u : ℕ → ℂ := fun k ↦ ((‖a (n k)‖ : ℝ) : ℂ) / a (n k)
  let f : ℕ → Lp ℂ ∞ unitIntervalVolume := fun k ↦ u k • walshLp ∞ (n k)
  have han_pos : ∀ k : ℕ, 0 < ‖a (n k)‖ := fun k ↦ hε.trans_le (hn_ge k)
  have han_ne : ∀ k : ℕ, a (n k) ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (han_pos k).ne'
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ by
    dsimp only [f, u]
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (han_pos k).ne', norm_walshLp, mul_one]
  have hTf : ∀ k : ℕ, T (f k) = ((‖a (n k)‖ : ℝ) : ℂ) • walshLp ∞ (n k) := fun k ↦ by
    dsimp only [f, u]
    rw [map_smul, hT.apply_walshLp (n k), smul_smul, div_mul_cancel₀ _ (han_ne k)]
  have hsep : ∀ k j : ℕ, k ≠ j → 2 * ε ≤ ‖T (f k) - T (f j)‖ := fun k j hkj ↦ by
    have hnkj : n k ≠ n j := hn_mono.injective.ne hkj
    rw [hTf k, hTf j]
    let g : ℝ → ℂ := fun x ↦
      ((‖a (n k)‖ * walshFun (n k) x - ‖a (n j)‖ * walshFun (n j) x : ℝ) : ℂ)
    have hae : (⇑(((‖a (n k)‖ : ℝ) : ℂ) • walshLp ∞ (n k) -
        ((‖a (n j)‖ : ℝ) : ℂ) • walshLp ∞ (n j)) : ℝ → ℂ) =ᵐ[unitIntervalVolume] g := by
      filter_upwards [
        Lp.coeFn_sub (((‖a (n k)‖ : ℝ) : ℂ) • walshLp ∞ (n k))
          (((‖a (n j)‖ : ℝ) : ℂ) • walshLp ∞ (n j)),
        Lp.coeFn_smul ((‖a (n k)‖ : ℝ) : ℂ) (walshLp ∞ (n k)),
        Lp.coeFn_smul ((‖a (n j)‖ : ℝ) : ℂ) (walshLp ∞ (n j)),
        coeFn_walshLp ∞ (n k), coeFn_walshLp ∞ (n j)] with x hsub hs1 hs2 h1 h2
      dsimp only [g]
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, h1, h2,
        walshC_def, walshC_def, smul_eq_mul, smul_eq_mul]
      push_cast
      rfl
    have hmeas : AEStronglyMeasurable g unitIntervalVolume :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_walshFun (n k))).sub
          (measurable_const.mul (measurable_walshFun (n j))))).aestronglyMeasurable
    have hne_top : eLpNormEssSup g unitIntervalVolume ≠ ∞ :=
      (Lp.eLpNorm_lt_top (((‖a (n k)‖ : ℝ) : ℂ) • walshLp ∞ (n k) -
        ((‖a (n j)‖ : ℝ) : ℂ) • walshLp ∞ (n j)) |>.trans_eq'
        (by rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hmeas])).ne
    have hsum_nn : 0 ≤ ‖a (n k)‖ + ‖a (n j)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle_ess : ENNReal.ofReal (2 * ε) ≤ eLpNormEssSup g unitIntervalVolume := by
      by_contra! hlt
      have hae_lt : ∀ᵐ x ∂unitIntervalVolume, ‖g x‖ₑ < ENNReal.ofReal (2 * ε) :=
        (ae_le_essSup (μ := unitIntervalVolume) (f := fun x ↦ ‖g x‖ₑ)).mono
          fun _ hx ↦ hx.trans_lt hlt
      have hsub : {x : ℝ | walshFun (n k) x ≠ walshFun (n j) x} ⊆
          {x : ℝ | ¬ ‖g x‖ₑ < ENNReal.ofReal (2 * ε)} := by
        intro x hx
        change walshFun (n k) x ≠ walshFun (n j) x at hx
        have h1 : walshFun (n k) x = 1 ∨ walshFun (n k) x = -1 :=
          sq_eq_one_iff.mp (walshFun_sq (n k) x)
        have h2 : walshFun (n j) x = 1 ∨ walshFun (n j) x = -1 :=
          sq_eq_one_iff.mp (walshFun_sq (n j) x)
        have hval : ‖g x‖ = ‖a (n k)‖ + ‖a (n j)‖ := by
          dsimp only [g]
          rw [Complex.norm_real, Real.norm_eq_abs]
          rcases h1 with hk1 | hk1 <;> rcases h2 with hj1 | hj1
          · exact absurd (hk1.trans hj1.symm) hx
          · rw [hk1, hj1, mul_one, mul_neg_one, sub_neg_eq_add, abs_of_nonneg hsum_nn]
          · rw [hk1, hj1, show ‖a (n k)‖ * -1 - ‖a (n j)‖ * 1 = -(‖a (n k)‖ + ‖a (n j)‖) by ring,
              abs_neg, abs_of_nonneg hsum_nn]
          · exact absurd (hk1.trans hj1.symm) hx
        rw [Set.mem_ofPred_eq, not_lt, ← ofReal_norm, hval]
        exact ENNReal.ofReal_le_ofReal (by linarith [hn_ge k, hn_ge j])
      exact measure_walshC_ne hnkj (measure_mono_null hsub (ae_iff.mp hae_lt))
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_exponent_top hmeas]
    have hle_real := ENNReal.toReal_mono hne_top hle_ess
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle_real
  exact not_isCompactOperator_of_unit_witness T f hf_norm (by positivity) hsep hcomp

/-- **Unified necessity `(i) ⇒ (ii)` of `\label{thm:compactLp}` for all `1 ≤ p ≤ ∞`**: every
compact Walsh multiplier on `Lp ℂ p unitIntervalVolume` has symbol tending to `0`. -/
theorem IsWalshMultiplier.tendsto_zero_of_isCompactOperator_ennreal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ℕ → ℂ} {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (hcomp : IsCompactOperator T) :
    Tendsto a atTop (𝓝 0) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact hT.tendsto_zero_of_isCompactOperator_top hcomp
  · obtain ⟨r, hr1, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ p = ENNReal.ofReal r :=
      ⟨p.toReal, by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p),
        (ENNReal.ofReal_toReal hp_top).symm⟩
    exact hT.tendsto_zero_of_isCompactOperator hr1 hcomp

end Necessity

section HilbertAndLpToL2

private theorem walshCoeff_walshMultiplierTrunc {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℕ → ℂ) (N : ℕ) (f : Lp ℂ p unitIntervalVolume) (m : ℕ) :
    walshCoeff (walshMultiplierTrunc p q a N f) m =
      if m ≤ N then a m * walshCoeff f m else 0 := by
  rw [← walshCoeffCLM_apply q m, walshMultiplierTrunc_apply, map_sum]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      walshCoeffCLM q m ((a n * walshCoeff f n) • walshLp q n) =
        if n = m then a n * walshCoeff f n else 0 := fun n _ ↦ by
    rw [map_smul, walshCoeffCLM_apply, walshCoeff_walshLp, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; simp [hnm]
    · intro hm_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm_mem
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnm : n ≠ m := fun h ↦ hm (Nat.le_of_lt_succ (h ▸ Finset.mem_range.mp hn))
    simp [hnm]

private theorem norm_sub_walshMultiplierTrunc_l2_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (haN : ∀ m : ℕ, N < m → ‖a m‖ ≤ M) :
    ‖T - walshMultiplierTrunc p 2 a N‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  have hsq : ‖(T - walshMultiplierTrunc p 2 a N) f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [← tsum_norm_sq_walshCoeff]
    have hcoeff : ∀ m : ℕ, walshCoeff ((T - walshMultiplierTrunc p 2 a N) f) m =
        if m ≤ N then 0 else a m * walshCoeff f m := fun m ↦ by
      rw [← walshCoeffCLM_apply 2 m, sub_apply, map_sub,
        walshCoeffCLM_apply, walshCoeffCLM_apply,
        hT.walshCoeff_apply hp_top f m, walshCoeff_walshMultiplierTrunc]
      split_ifs <;> simp
    have hterm_le : ∀ m : ℕ,
        ‖walshCoeff ((T - walshMultiplierTrunc p 2 a N) f) m‖ ^ 2 ≤
          M ^ 2 * ‖walshCoeff f m‖ ^ 2 := fun m ↦ by
      rw [hcoeff m]
      split_ifs with hm
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · rw [norm_mul, mul_pow]
        have hm_gt : N < m := Nat.lt_of_not_ge hm
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (haN m hm_gt) 2) (sq_nonneg _)
    let f2 : Lp ℂ 2 unitIntervalVolume := lpInclusionCLM p 2 hp2 f
    have hf2_coeff : ∀ m : ℕ, walshCoeff f m = walshCoeff f2 m := fun m ↦
      (walshCoeff_lpInclusionCLM hp2 f m).symm
    have hsumm_f : Summable (fun m : ℕ ↦ ‖walshCoeff f m‖ ^ 2) := by
      simp_rw [hf2_coeff]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hm := (memℓp_gen_iff h2).mp (walshHilbertBasisC.repr f2).prop
      simpa [walshHilbertBasisC_repr_apply] using hm
    have hsumm_lhs : Summable
        (fun m : ℕ ↦ ‖walshCoeff ((T - walshMultiplierTrunc p 2 a N) f) m‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hsumm_f.mul_left (M ^ 2))
    calc ∑' m : ℕ, ‖walshCoeff ((T - walshMultiplierTrunc p 2 a N) f) m‖ ^ 2
        ≤ ∑' m : ℕ, M ^ 2 * ‖walshCoeff f m‖ ^ 2 :=
          hsumm_lhs.tsum_le_tsum hterm_le (hsumm_f.mul_left (M ^ 2))
      _ = M ^ 2 * ∑' m : ℕ, ‖walshCoeff f2 m‖ ^ 2 := by
          simp_rw [← hf2_coeff]
          exact tsum_mul_left
      _ = M ^ 2 * ‖f2‖ ^ 2 := by rw [tsum_norm_sq_walshCoeff f2]
      _ ≤ M ^ 2 * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_lpInclusionCLM_apply_le hp2 f) 2)
            (sq_nonneg M)
      _ = (M * ‖f‖) ^ 2 := (mul_pow M ‖f‖ 2).symm
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg f)) (by simpa [sq] using hsq)

private theorem tendsto_walshMultiplierTrunc_l2_of_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ walshMultiplierTrunc p 2 a N) atTop (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨N₀, hN₀⟩ := ha (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖T - walshMultiplierTrunc p 2 a N‖ ≤ ε / 2 := by
    refine norm_sub_walshMultiplierTrunc_l2_le hp2 hp_top hT (half_pos hε).le fun m hm ↦ ?_
    have hlt := hN₀ m (hN.trans hm.le)
    rw [dist_zero_right] at hlt
    exact hlt.le
  exact hle.trans_lt (half_lt_self hε)

/-- **Exact `L^2[0, 1]` compactness characterization** (`\label{thm:compactLp}` at `p = 2`): a
bounded Walsh multiplier on `L^2[0, 1]` is compact if and only if its symbol tends to `0`. -/
theorem isCompactOperator_iff_tendsto_zero_two {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) :
    IsCompactOperator T ↔ Tendsto a atTop (𝓝 0) := by
  refine ⟨hT.tendsto_zero_of_isCompactOperator_ennreal, fun ha ↦ ?_⟩
  exact isCompactOperator_of_tendsto
    (tendsto_walshMultiplierTrunc_l2_of_tendsto_zero le_rfl ENNReal.ofNat_ne_top hT ha)
    (Eventually.of_forall fun N ↦ isCompactOperator_walshMultiplierTrunc 2 2 a N)

/-- **Necessity of `a_n → 0` for `L^p → L^2` Walsh multipliers (`1 ≤ p ≤ ∞`)**
(`\label{thm:compactLpL2}` necessity, including `p = ∞`): if `T : L^p[0, 1] →L[ℂ] L^2[0, 1]` is a
compact Walsh multiplier, then `a_n → 0`. -/
theorem IsWalshMultiplier.tendsto_zero_of_isCompactOperator_lp_to_l2 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ℕ → ℂ} {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (hcomp : IsCompactOperator T) :
    Tendsto a atTop (𝓝 0) := by
  by_contra ha
  obtain ⟨ε, hε, n, hn_mono, hn_ge⟩ := exists_strictMono_norm_ge_of_not_tendsto_zero ha
  let f : ℕ → Lp ℂ p unitIntervalVolume := fun k ↦ walshLp p (n k)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ by
    dsimp only [f]
    rw [norm_walshLp]
  have hsep : ∀ k j : ℕ, k ≠ j → Real.sqrt 2 * ε ≤ ‖T (f k) - T (f j)‖ := fun k j hkj ↦ by
    have hnkj : n k ≠ n j := hn_mono.injective.ne hkj
    dsimp only [f]
    rw [hT.apply_walshLp (n k), hT.apply_walshLp (n j)]
    have hsq : (Real.sqrt 2 * ε) ^ 2 ≤
        ‖a (n k) • walshLp 2 (n k) - a (n j) • walshLp 2 (n j)‖ ^ 2 := by
      have horth : ⟪a (n k) • walshLp 2 (n k), a (n j) • walshLp 2 (n j)⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_walshLp_two]
        simp [hnkj]
      have hpyth : ‖a (n k) • walshLp 2 (n k) - a (n j) • walshLp 2 (n j)‖ ^ 2 =
          ‖a (n k)‖ ^ 2 + ‖a (n j)‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), horth, RCLike.re_to_complex, Complex.zero_re, mul_zero,
          sub_zero, norm_smul, norm_smul, norm_walshLp, norm_walshLp, mul_one, mul_one]
      rw [hpyth, mul_pow, Real.sq_sqrt zero_le_two]
      have hk2 : ε ^ 2 ≤ ‖a (n k)‖ ^ 2 := pow_le_pow_left₀ hε.le (hn_ge k) 2
      have hj2 : ε ^ 2 ≤ ‖a (n j)‖ ^ 2 := pow_le_pow_left₀ hε.le (hn_ge j) 2
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
  exact not_isCompactOperator_of_unit_witness T f hf_norm (by positivity) hsep hcomp

/-- **Exact `L^p[0, 1] → L^2[0, 1]` compactness criterion (`2 ≤ p < ∞`)**
(`\label{thm:compactLpL2}`): a bounded Walsh multiplier `T : L^p[0, 1] →L[ℂ] L^2[0, 1]` is compact
if and only if its symbol tends to `0`. -/
theorem isCompactOperator_iff_tendsto_zero_lp_to_l2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) :
    IsCompactOperator T ↔ Tendsto a atTop (𝓝 0) := by
  refine ⟨hT.tendsto_zero_of_isCompactOperator_lp_to_l2, fun ha ↦ ?_⟩
  exact isCompactOperator_of_tendsto
    (tendsto_walshMultiplierTrunc_l2_of_tendsto_zero hp2 hp_top hT ha)
    (Eventually.of_forall fun N ↦ isCompactOperator_walshMultiplierTrunc p 2 a N)

end HilbertAndLpToL2

section RepairedSufficiency

/-- **Subsequential truncation norm criterion**: if a subsequence of finite-rank Walsh multiplier
truncations converges in operator norm to `T`, then `T` is compact. -/
theorem isCompactOperator_of_tendsto_walshMultiplierTrunc {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ℕ → ℂ} {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    {φ : ℕ → ℕ}
    (htend : Tendsto (fun k : ℕ ↦ ‖T - walshMultiplierTrunc p p a (φ k)‖) atTop (𝓝 0)) :
    IsCompactOperator T := by
  have hlim : Tendsto (fun k : ℕ ↦ walshMultiplierTrunc p p a (φ k)) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine htend.congr fun k ↦ ?_
    rw [norm_sub_rev]
  exact isCompactOperator_of_tendsto hlim
    (Eventually.of_forall fun k ↦ isCompactOperator_walshMultiplierTrunc p p a (φ k))

/-- **Dyadic Walsh partial sum operator** `S_{2^k}` on `Lp ℂ p unitIntervalVolume`, defined as the
finite-rank Walsh multiplier truncation of symbol `1` up to `2 ^ k - 1`. -/
noncomputable def walshPartialSumPow (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume :=
  walshMultiplierTrunc p p (fun _ ↦ 1) (2 ^ k - 1)

/-- Unfolding lemma for `walshPartialSumPow`. -/
theorem walshPartialSumPow_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    walshPartialSumPow p k = walshMultiplierTrunc p p (fun _ ↦ 1) (2 ^ k - 1) := by
  rw [walshPartialSumPow]

/-- Evaluation of `walshPartialSumPow` as a finite sum over `Finset.range (2 ^ k)`. -/
@[simp]
theorem walshPartialSumPow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
    (f : Lp ℂ p unitIntervalVolume) :
    walshPartialSumPow p k f =
      ∑ n ∈ Finset.range (2 ^ k), walshCoeff f n • walshLp p n := by
  have hk : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  rw [walshPartialSumPow_def, walshMultiplierTrunc_apply, hk]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [one_mul]

private theorem biUnion_dyadicIco_range (k : ℕ) :
    (⋃ m ∈ Finset.range (2 ^ k), dyadicIco k m) = Set.Ico (0 : ℝ) 1 := by
  have haux : ∀ M : ℕ, (⋃ m ∈ Finset.range M, dyadicIco k m) =
      Set.Ico (0 : ℝ) ((M : ℝ) / 2 ^ k) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      have hsucc : (⋃ m ∈ Finset.range (M + 1), dyadicIco k m) =
          (⋃ m ∈ Finset.range M, dyadicIco k m) ∪ dyadicIco k M := by
        ext x
        simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨m, hm, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact Or.inl ⟨m, hlt, hx⟩
          · exact Or.inr hx
        · rintro (⟨m, hm, hx⟩ | hx)
          · exact ⟨m, Nat.lt_succ_of_lt hm, hx⟩
          · exact ⟨M, Nat.lt_succ_self M, hx⟩
      rw [hsucc, ih, dyadicIco_def]
      push_cast
      exact Set.Ico_union_Ico_eq_Ico (by positivity) (by gcongr; linarith)
  rw [haux (2 ^ k)]
  have hdiv : ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 := by
    push_cast
    exact div_self (by positivity)
  rw [hdiv]

private theorem pairwiseDisjoint_dyadicIco (k : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (2 ^ k)) : Set ℕ) (dyadicIco k) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_dyadicIco_iff] at hx1 hx2
  exact hne (Nat.cast_injective (hx1.symm.trans hx2))

private theorem measure_dyadicIco_unitIntervalVolume {k m : ℕ} (hm : m < 2 ^ k) :
    unitIntervalVolume (dyadicIco k m) = ((2 : ℝ≥0∞) ^ k)⁻¹ ∧
      unitIntervalVolume.real (dyadicIco k m) = ((2 : ℝ) ^ k)⁻¹ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsub : dyadicIco k m ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [dyadicIco_def]
    refine Set.Ico_subset_Ico (by positivity) ?_
    rw [div_le_one hpos]
    have hm1 : m + 1 ≤ 2 ^ k := hm
    exact_mod_cast hm1
  have hvol : unitIntervalVolume (dyadicIco k m) = volume (dyadicIco k m) := by
    rw [unitIntervalVolume_eq_restrict_Ico,
      Measure.restrict_apply (by rw [dyadicIco_def]; exact measurableSet_Ico),
      Set.inter_eq_self_of_subset_left hsub]
  have hmeas : volume (dyadicIco k m) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [dyadicIco_def, Real.volume_Ico]
    have hdiff : ((m : ℝ) + 1) / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
      field_simp [hpos.ne']
      ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow zero_le_two]
    norm_num
  have hreal : unitIntervalVolume.real (dyadicIco k m) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [measureReal_def, hvol, hmeas, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  exact ⟨hvol.trans hmeas, hreal⟩

/-- **Dyadic conditional-expectation representation of `walshPartialSumPow`**: almost everywhere
on `(0, 1)`, `S_{2^k} f` equals the step function taking the dyadic cell average
`2^k ∫_{I_{k, m}} f` on each dyadic interval `I_{k, m} = [m 2^{-k}, (m + 1) 2^{-k})`. -/
theorem coeFn_walshPartialSumPow (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
    (f : Lp ℂ p unitIntervalVolume) :
    (⇑(walshPartialSumPow p k f) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      fun x ↦ ∑ m ∈ Finset.range (2 ^ k),
        (dyadicIco k m).indicator
          (fun _ ↦ ((2 : ℝ) ^ k : ℂ) *
            ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume) x := by
  classical
  have hf_int : Integrable (f : ℝ → ℂ) unitIntervalVolume := (Lp.memLp f).integrable Fact.out
  have hsum_ae : (⇑(walshPartialSumPow p k f) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      fun x ↦ ∑ n ∈ Finset.range (2 ^ k), walshCoeff f n * walshC n x := by
    rw [walshPartialSumPow_apply]
    have h1 := Lp.coeFn_fun_finsetSum (Finset.range (2 ^ k))
      (fun n ↦ walshCoeff f n • walshLp p n)
    have h2 : ∀ n ∈ Finset.range (2 ^ k),
        (⇑(walshCoeff f n • walshLp p n) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
          fun x ↦ walshCoeff f n * walshC n x := fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (walshCoeff f n) (walshLp p n),
        coeFn_walshLp p n] with x hs hw
      rw [hs, Pi.smul_apply, hw, smul_eq_mul]
    filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet _)).mpr h2] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun n hn ↦ hx2 n hn
  have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  have hrest_Ico : unitIntervalVolume.restrict (Set.Ico (0 : ℝ) 1) = unitIntervalVolume := by
    rw [unitIntervalVolume_eq_restrict_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_self]
  have hcoeff_split : ∀ n ∈ Finset.range (2 ^ k),
      walshCoeff f n = ∑ m ∈ Finset.range (2 ^ k),
        (walshSign k m n : ℂ) * ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume := by
    intro n hn
    have hn_lt : n < 2 ^ k := Finset.mem_range.mp hn
    let gn : ℝ → ℂ := fun t ↦ (f : ℝ → ℂ) t * walshC n t
    have huniv : ∫ t, gn t ∂unitIntervalVolume =
        ∫ t in Set.Ico (0 : ℝ) 1, gn t ∂unitIntervalVolume := by
      rw [hrest_Ico]
    rw [walshCoeff_def, huniv, ← biUnion_dyadicIco_range k,
      integral_biUnion_finset (Finset.range (2 ^ k))
        (fun _ _ ↦ by rw [dyadicIco_def]; exact measurableSet_Ico)
        (pairwiseDisjoint_dyadicIco k)
        (fun _ _ ↦ (integrable_mul_walshC hf_int n).integrableOn)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : EqOn gn (fun t ↦ (walshSign k m n : ℂ) * (f : ℝ → ℂ) t) (dyadicIco k m) :=
      fun t ht ↦ by
        dsimp only [gn]
        rw [walshC_def, walshFun_on_dyadicIco ht hn_lt, mul_comm]
    rw [setIntegral_congr_fun (by rw [dyadicIco_def]; exact measurableSet_Ico) hcongr,
      integral_const_mul]
  filter_upwards [hsum_ae, hIoo] with x hx hmem_x
  rw [hx]
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hmem_x
  calc ∑ n ∈ Finset.range (2 ^ k), walshCoeff f n * walshC n x
      = ∑ n ∈ Finset.range (2 ^ k),
          (∑ m ∈ Finset.range (2 ^ k),
            (walshSign k m n : ℂ) * ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume) *
            walshC n x := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hcoeff_split n hn]
    _ = ∑ m ∈ Finset.range (2 ^ k),
          (∑ n ∈ Finset.range (2 ^ k), ((walshSign k m n * walshFun n x : ℝ) : ℂ)) *
            ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume := by
          trans ∑ n ∈ Finset.range (2 ^ k), ∑ m ∈ Finset.range (2 ^ k),
            ((walshSign k m n : ℂ) * ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume) *
              walshC n x
          · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_mul _ _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [walshC_def]
            push_cast
            ring
    _ = ∑ m ∈ Finset.range (2 ^ k),
          (dyadicIco k m).indicator
            (fun _ ↦ ((2 : ℝ) ^ k : ℂ) * ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume)
            x := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < 2 ^ k := Finset.mem_range.mp hm
          rw [← Complex.ofReal_sum, sum_walshSign_mul_walshFun hm_lt hx_Ico]
          by_cases hxm : x ∈ dyadicIco k m
          · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm]
            push_cast
            rfl
          · simp [Set.indicator_of_notMem hxm]

/-- **Contractivity of dyadic Walsh partial sums `S_{2^k}` on all `L^p[0, 1]` (`1 ≤ p ≤ ∞`)**:
since `S_{2^k}` is the conditional expectation onto the finite dyadic σ-algebra of mesh `2^{-k}`,
`‖walshPartialSumPow p k‖ ≤ 1`. -/
theorem norm_walshPartialSumPow_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    ‖walshPartialSumPow p k‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  let avgVal : ℕ → ℂ := fun m ↦
    ((2 : ℝ) ^ k : ℂ) * ∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume
  let stepFn : ℝ → ℂ := fun x ↦
    ∑ m ∈ Finset.range (2 ^ k), (dyadicIco k m).indicator (fun _ ↦ avgVal m) x
  have hae : (⇑(walshPartialSumPow p k f) : ℝ → ℂ) =ᵐ[unitIntervalVolume] stepFn :=
    coeFn_walshPartialSumPow p k f
  have hmeas_step : Measurable stepFn := by
    refine Finset.measurable_sum _ fun m _ ↦ ?_
    exact measurable_const.indicator (by rw [dyadicIco_def]; exact measurableSet_Ico)
  have hp_disj := pairwiseDisjoint_dyadicIco k
  have hstep_on : ∀ {m : ℕ} (hm : m < 2 ^ k) {x : ℝ}, x ∈ dyadicIco k m →
      stepFn x = avgVal m := fun {m} hm {x} hx ↦ by
    dsimp only [stepFn]
    rw [Finset.sum_eq_single m]
    · exact Set.indicator_of_mem hx _
    · intro j hj hjm
      have hnot : x ∉ dyadicIco k j :=
        Set.disjoint_left.mp (hp_disj (Finset.mem_range.mpr hm) hj hjm.symm) hx
      exact Set.indicator_of_notMem hnot _
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr hm) hm_mem
  have hf_int : Integrable (f : ℝ → ℂ) unitIntervalVolume := (Lp.memLp f).integrable Fact.out
  have hnorm_two_pow : ‖((2 : ℝ) ^ k : ℂ)‖ = (2 : ℝ) ^ k := by
    rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_exponent_top hmeas_step.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
    have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [unitIntervalVolume_def]
      exact ae_restrict_mem measurableSet_Ioo
    have hf_ae_le : ∀ᵐ x ∂unitIntervalVolume, ‖(f : ℝ → ℂ) x‖ ≤ ‖f‖ := by
      have h1 := ae_le_essSup (μ := unitIntervalVolume) (f := fun x ↦ ‖(f : ℝ → ℂ) x‖ₑ)
      filter_upwards [h1] with x hx
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      have htop : eLpNormEssSup (f : ℝ → ℂ) unitIntervalVolume ≠ ∞ := by
        have hlt := Lp.eLpNorm_lt_top f
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hlt
        exact hlt.ne
      have hreal := ENNReal.toReal_mono htop hx
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hIoo.mono fun x hx ↦ ?_)
    have hx_mem : x ∈ ⋃ m ∈ Finset.range (2 ^ k), dyadicIco k m := by
      rw [biUnion_dyadicIco_range]
      exact Set.Ioo_subset_Ico_self hx
    rw [Set.mem_iUnion₂] at hx_mem
    obtain ⟨m, hm, hxm⟩ := hx_mem
    have hm_lt : m < 2 ^ k := Finset.mem_range.mp hm
    rw [← ofReal_norm, hstep_on hm_lt hxm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hbound_int : ‖∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume‖ ≤
        ‖f‖ * ((2 : ℝ) ^ k)⁻¹ := by
      rw [← (measure_dyadicIco_unitIntervalVolume hm_lt).2]
      exact norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _)
        (hf_ae_le.mono fun _ ht _ ↦ ht)
    dsimp only [avgVal]
    rw [norm_mul, hnorm_two_pow]
    calc (2 : ℝ) ^ k * ‖∫ t in dyadicIco k m, (f : ℝ → ℂ) t ∂unitIntervalVolume‖
        ≤ (2 : ℝ) ^ k * (‖f‖ * ((2 : ℝ) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hbound_int hpos.le
      _ = ‖f‖ := by field_simp [hpos.ne']
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hpr_pos : 0 < p.toReal := zero_lt_one.trans_le hpr1
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg f), ofReal_norm, ofReal_norm,
      Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_step.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f)]
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hpr_pos).le
    have hrest_Ico : unitIntervalVolume.restrict (Set.Ico (0 : ℝ) 1) = unitIntervalVolume := by
      rw [unitIntervalVolume_eq_restrict_Ico, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_self]
    have hsplit : ∀ g : ℝ → ℝ≥0∞,
        ∫⁻ x, g x ∂unitIntervalVolume =
          ∑ m ∈ Finset.range (2 ^ k), ∫⁻ x in dyadicIco k m, g x ∂unitIntervalVolume :=
      fun g ↦ by
        have h1 : ∫⁻ x, g x ∂unitIntervalVolume =
            ∫⁻ x in Set.Ico (0 : ℝ) 1, g x ∂unitIntervalVolume := by
          rw [hrest_Ico]
        rw [h1, ← biUnion_dyadicIco_range k,
          lintegral_biUnion_finset hp_disj
            (fun _ _ ↦ by rw [dyadicIco_def]; exact measurableSet_Ico)]
    rw [hsplit, hsplit]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < 2 ^ k := Finset.mem_range.mp hm
    obtain ⟨hmeas_m, hreal_m⟩ := measure_dyadicIco_unitIntervalVolume hm_lt
    have hm_ne_zero : unitIntervalVolume (dyadicIco k m) ≠ 0 := by
      rw [hmeas_m]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    have hm_ne_top : unitIntervalVolume (dyadicIco k m) ≠ ∞ := measure_ne_top _ _
    have hcongr_m : ∀ x ∈ dyadicIco k m,
        ‖stepFn x‖ₑ ^ p.toReal = ENNReal.ofReal (‖avgVal m‖ ^ p.toReal) := fun x hx ↦ by
      rw [hstep_on hm_lt hx, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]
    rw [setLIntegral_congr_fun (by rw [dyadicIco_def]; exact measurableSet_Ico) hcongr_m,
      setLIntegral_const, hmeas_m]
    have havg_le : ‖avgVal m‖ ≤ ⨍ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ∂unitIntervalVolume := by
      dsimp only [avgVal]
      rw [setAverage_eq, hreal_m, inv_inv, smul_eq_mul, norm_mul, hnorm_two_pow]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    have hint_rpow : Integrable (fun t ↦ ‖(f : ℝ → ℂ) t‖ ^ p.toReal) unitIntervalVolume :=
      (Lp.memLp f).integrable_norm_rpow hp0 hp_top
    have hjensen : (⨍ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ∂unitIntervalVolume) ^ p.toReal ≤
        ⨍ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ^ p.toReal ∂unitIntervalVolume :=
      (convexOn_rpow hpr1).map_set_average_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hpr_pos.le)
        isClosed_Ici hm_ne_zero hm_ne_top (ae_of_all _ fun _ ↦ norm_nonneg _)
        hf_int.norm.integrableOn hint_rpow.integrableOn
    have hpow_le : ‖avgVal m‖ ^ p.toReal ≤
        ((2 : ℝ) ^ k) * ∫ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ^ p.toReal ∂unitIntervalVolume := by
      have h1 := (Real.rpow_le_rpow (norm_nonneg _) havg_le hpr_pos.le).trans hjensen
      rwa [setAverage_eq, hreal_m, inv_inv, smul_eq_mul] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hinv_eq : ((2 : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow zero_le_two]
      norm_num
    rw [hinv_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hmul_le : ‖avgVal m‖ ^ p.toReal * ((2 : ℝ) ^ k)⁻¹ ≤
        ∫ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ^ p.toReal ∂unitIntervalVolume := by
      calc ‖avgVal m‖ ^ p.toReal * ((2 : ℝ) ^ k)⁻¹
          ≤ ((2 : ℝ) ^ k * ∫ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ^ p.toReal ∂unitIntervalVolume) *
              ((2 : ℝ) ^ k)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = ∫ t in dyadicIco k m, ‖(f : ℝ → ℂ) t‖ ^ p.toReal ∂unitIntervalVolume := by
            field_simp [hpos.ne']
    refine (ENNReal.ofReal_le_ofReal hmul_le).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_rpow.integrableOn
      (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]

private theorem walshMultiplierTrunc_two_pow_eq_comp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ∞)
    {a : ℕ → ℂ} {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    (hTr : IsWalshMultiplier a Tr) (k : ℕ) :
    walshMultiplierTrunc r r a (2 ^ k - 1) = (walshPartialSumPow r k).comp Tr := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hk : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  rw [walshMultiplierTrunc_apply, hk, ContinuousLinearMap.comp_apply, walshPartialSumPow_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hTr.walshCoeff_apply hr_top f n]

private theorem norm_sub_walshMultiplierTrunc_two_pow_le_two_mul {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr_top : r ≠ ∞) {a : ℕ → ℂ}
    {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    (hTr : IsWalshMultiplier a Tr) (k : ℕ) :
    ‖Tr - walshMultiplierTrunc r r a (2 ^ k - 1)‖ ≤ 2 * ‖Tr‖ := by
  rw [walshMultiplierTrunc_two_pow_eq_comp hr_top hTr k]
  calc ‖Tr - (walshPartialSumPow r k).comp Tr‖
      ≤ ‖Tr‖ + ‖(walshPartialSumPow r k).comp Tr‖ := norm_sub_le _ _
    _ ≤ ‖Tr‖ + ‖walshPartialSumPow r k‖ * ‖Tr‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Tr‖ + 1 * ‖Tr‖ := by
        gcongr
        exact norm_walshPartialSumPow_le_one r k
    _ = 2 * ‖Tr‖ := by ring

private noncomputable def remMultiplierSimple (a : ℕ → ℂ)
    (T2 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) (k : ℕ) :
    SimpleFunc ℝ ℂ →ₗ[ℂ] (ℝ →ₘ[unitIntervalVolume] ℂ) where
  toFun s :=
    ((T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1))
      ((s.memLp_of_isFiniteMeasure 2 unitIntervalVolume).toLp s) :
      ℝ →ₘ[unitIntervalVolume] ℂ)
  map_add' s t := by
    let hs := s.memLp_of_isFiniteMeasure 2 unitIntervalVolume
    let ht := t.memLp_of_isFiniteMeasure 2 unitIntervalVolume
    let hst := (s + t).memLp_of_isFiniteMeasure 2 unitIntervalVolume
    have heq : hst.toLp ⇑(s + t) = hs.toLp s + ht.toLp t := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmap : (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (hst.toLp ⇑(s + t)) =
        (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (hs.toLp s) +
          (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (ht.toLp t) := by
      rw [heq, map_add]
    exact congrArg (fun u : Lp ℂ 2 unitIntervalVolume ↦ (u : ℝ →ₘ[unitIntervalVolume] ℂ)) hmap
  map_smul' c s := by
    let hs := s.memLp_of_isFiniteMeasure 2 unitIntervalVolume
    let hcs := (c • s).memLp_of_isFiniteMeasure 2 unitIntervalVolume
    have heq : hcs.toLp ⇑(c • s) = c • hs.toLp s := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmap : (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (hcs.toLp ⇑(c • s)) =
        c • (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (hs.toLp s) := by
      rw [heq, map_smul]
    exact congrArg (fun u : Lp ℂ 2 unitIntervalVolume ↦ (u : ℝ →ₘ[unitIntervalVolume] ℂ)) hmap

private theorem remMultiplierSimple_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    {a : ℕ → ℂ} {Tq : Lp ℂ q unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    {T2 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hTq : IsWalshMultiplier a Tq) (hT2 : IsWalshMultiplier a T2)
    (k : ℕ) (s : SimpleFunc ℝ ℂ) :
    (⇑(remMultiplierSimple a T2 k s) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      ⇑((Tq - walshMultiplierTrunc q q a (2 ^ k - 1))
        ((s.memLp_of_isFiniteMeasure q unitIntervalVolume).toLp s)) := by
  let hs2 := s.memLp_of_isFiniteMeasure 2 unitIntervalVolume
  let hsq := s.memLp_of_isFiniteMeasure q unitIntervalVolume
  let u2 := (T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)) (hs2.toLp s)
  let uq := (Tq - walshMultiplierTrunc q q a (2 ^ k - 1)) (hsq.toLp s)
  have hu2_int : Integrable (u2 : ℝ → ℂ) unitIntervalVolume := (Lp.memLp u2).integrable one_le_two
  have huq_int : Integrable (uq : ℝ → ℂ) unitIntervalVolume := (Lp.memLp uq).integrable Fact.out
  have hdiff_zero : (fun x ↦ (u2 : ℝ → ℂ) x - (uq : ℝ → ℂ) x) =ᵐ[unitIntervalVolume] 0 := by
    refine ae_eq_zero_of_forall_walshCoeff_eq_zero (hu2_int.sub huq_int) fun m ↦ ?_
    have hsub_coeff : walshCoeff (fun x ↦ (u2 : ℝ → ℂ) x - (uq : ℝ → ℂ) x) m =
        walshCoeff u2 m - walshCoeff uq m := by
      simp only [walshCoeff_def, sub_mul]
      exact integral_sub (integrable_mul_walshC hu2_int m) (integrable_mul_walshC huq_int m)
    rw [hsub_coeff]
    have hc2 : walshCoeff u2 m =
        if m ≤ 2 ^ k - 1 then 0 else a m * walshCoeff (⇑s) m := by
      dsimp only [u2]
      rw [← walshCoeffCLM_apply 2 m, sub_apply, map_sub, walshCoeffCLM_apply,
        walshCoeffCLM_apply, hT2.walshCoeff_apply ENNReal.ofNat_ne_top _ m,
        walshCoeff_walshMultiplierTrunc, walshCoeff_congr_ae hs2.coeFn_toLp]
      split_ifs <;> simp
    have hcq : walshCoeff uq m =
        if m ≤ 2 ^ k - 1 then 0 else a m * walshCoeff (⇑s) m := by
      dsimp only [uq]
      rw [← walshCoeffCLM_apply q m, sub_apply, map_sub, walshCoeffCLM_apply,
        walshCoeffCLM_apply, hTq.walshCoeff_apply hq_top _ m,
        walshCoeff_walshMultiplierTrunc, walshCoeff_congr_ae hsq.coeFn_toLp]
      split_ifs <;> simp
    rw [hc2, hcq, sub_self]
  filter_upwards [hdiff_zero] with x hx
  exact sub_eq_zero.mp hx

private theorem eLpNorm_remMultiplierSimple_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    {a : ℕ → ℂ} {Tq : Lp ℂ q unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    {T2 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hTq : IsWalshMultiplier a Tq) (hT2 : IsWalshMultiplier a T2)
    (k : ℕ) {M : ℝ≥0} (hM : ‖Tq - walshMultiplierTrunc q q a (2 ^ k - 1)‖ ≤ M)
    (s : SimpleFunc ℝ ℂ) :
    eLpNorm (remMultiplierSimple a T2 k s) q unitIntervalVolume ≤
      M * eLpNorm (⇑s) q unitIntervalVolume := by
  have hae := remMultiplierSimple_ae_eq hq_top hTq hT2 k s
  let hsq := s.memLp_of_isFiniteMeasure q unitIntervalVolume
  rw [eLpNorm_congr_ae hae]
  refine (ContinuousLinearMap.eLpNorm_apply_le_of_norm_le _ hM (hsq.toLp s)).trans_eq ?_
  rw [eLpNorm_congr_ae hsq.coeFn_toLp]

private theorem norm_sub_walshMultiplierTrunc_interp_le {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ∞) (hr_top : r ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * 2⁻¹)
    {a : ℕ → ℂ}
    {Tp : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    {T2 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hTp : IsWalshMultiplier a Tp) (hTr : IsWalshMultiplier a Tr)
    (hT2 : IsWalshMultiplier a T2) (k : ℕ) :
    ‖Tp - walshMultiplierTrunc p p a (2 ^ k - 1)‖ ≤
      (2 * ‖Tr‖) ^ (1 - θ) * ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖ ^ θ := by
  let M₀ : ℝ≥0 := ⟨2 * ‖Tr‖, by positivity⟩
  let M₁ : ℝ≥0 := ⟨‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖, norm_nonneg _⟩
  have hM₀ : ‖Tr - walshMultiplierTrunc r r a (2 ^ k - 1)‖ ≤ M₀ :=
    norm_sub_walshMultiplierTrunc_two_pow_le_two_mul hr_top hTr k
  have hM₁ : ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖ ≤ M₁ := le_rfl
  let C : ℝ≥0 := M₀ ^ (1 - θ) * M₁ ^ θ
  have hsimple : ∀ (g : SimpleFunc ℝ ℂ) (hg : MemLp g p unitIntervalVolume),
      eLpNorm ((Tp - walshMultiplierTrunc p p a (2 ^ k - 1)) (hg.toLp g)) p unitIntervalVolume ≤
        (C : ℝ≥0∞) * eLpNorm g p unitIntervalVolume := by
    intro g hg
    have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
      (T := remMultiplierSimple a T2 k) (μ := unitIntervalVolume) (ν := unitIntervalVolume)
      (Fact.out : 1 ≤ r) one_le_two hθ hpθ hpθ hp_top (M₀ := M₀) (M₁ := M₁)
      (eLpNorm_remMultiplierSimple_le hr_top hTr hT2 k hM₀)
      (eLpNorm_remMultiplierSimple_le ENNReal.ofNat_ne_top hT2 hT2 k hM₁) g
    have hae := remMultiplierSimple_ae_eq hp_top hTp hT2 k g
    have htoLp : (g.memLp_of_isFiniteMeasure p unitIntervalVolume).toLp g = hg.toLp g :=
      MemLp.toLp_congr _ _ Filter.EventuallyEq.rfl
    rw [eLpNorm_congr_ae hae, htoLp] at key
    exact key
  have hC_eq : (C : ℝ) =
      (2 * ‖Tr‖) ^ (1 - θ) * ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖ ^ θ := by
    change ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    rfl
  rw [← hC_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ C.prop fun f ↦ ?_
  have hf_bound := ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc hp_top
    (Tp - walshMultiplierTrunc p p a (2 ^ k - 1)) Fact.out hp_top hsimple f (Lp.memLp f)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
    hf_bound
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, ← Lp.norm_def] at hreal

private theorem isCompactOperator_of_interp_two {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ∞) (hr_top : r ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * 2⁻¹)
    {a : ℕ → ℂ}
    {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    {Tp : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hTr : IsWalshMultiplier a Tr) (hTp : IsWalshMultiplier a Tp)
    (ha : Tendsto a atTop (𝓝 0)) :
    IsCompactOperator Tp := by
  let T2 := walshMultiplierTwoOfBdd a ‖Tr‖ (norm_nonneg Tr) hTr.norm_symbol_le
  have hT2 : IsWalshMultiplier a T2 :=
    isWalshMultiplier_walshMultiplierTwoOfBdd a ‖Tr‖ (norm_nonneg Tr) hTr.norm_symbol_le
  have hlim2 : Tendsto (fun N : ℕ ↦ ‖T2 - walshMultiplierTrunc 2 2 a N‖) atTop (𝓝 0) := by
    have ht := tendsto_walshMultiplierTrunc_l2_of_tendsto_zero le_rfl ENNReal.ofNat_ne_top hT2 ha
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht
    exact ht.congr fun N ↦ norm_sub_rev _ _
  have hsubseq : Tendsto (fun k : ℕ ↦ (2 ^ k - 1 : ℕ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun k hk ↦ ?_⟩
    have hlt : b + 1 < 2 ^ k := lt_of_le_of_lt hk Nat.lt_two_pow_self
    omega
  have hlim2_pow :
      Tendsto (fun k : ℕ ↦ ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖) atTop (𝓝 0) :=
    hlim2.comp hsubseq
  have hrhs_tend : Tendsto
      (fun k : ℕ ↦ (2 * ‖Tr‖) ^ (1 - θ) * ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖ ^ θ)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ‖T2 - walshMultiplierTrunc 2 2 a (2 ^ k - 1)‖ ^ θ) atTop
        (𝓝 ((0 : ℝ) ^ θ)) :=
      hlim2_pow.rpow_const (Or.inr hθ.1.le)
    rw [Real.zero_rpow hθ.1.ne'] at hpow
    simpa using hpow.const_mul ((2 * ‖Tr‖) ^ (1 - θ))
  refine isCompactOperator_of_tendsto_walshMultiplierTrunc (a := a) (φ := fun k ↦ 2 ^ k - 1) ?_
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_sub_walshMultiplierTrunc_interp_le hp_top hr_top hθ hpθ hTp hTr hT2) hrhs_tend

/-- **Riesz–Thorin outer-exponent compactness criterion below `2` (`1 ≤ r < p < 2`)**: if `a_n → 0`
and `a` induces a bounded Walsh multiplier on `L^r[0, 1]` for some `1 ≤ r < p < 2`, then any
bounded Walsh multiplier on `L^p[0, 1]` with symbol `a` is compact. -/
theorem isCompactOperator_of_isWalshMultiplier_outer_lt_two {r p : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ p)] (hrp : r < p) (hp2 : p < 2) {a : ℕ → ℂ}
    {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    {Tp : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hTr : IsWalshMultiplier a Tr) (hTp : IsWalshMultiplier a Tp)
    (ha : Tendsto a atTop (𝓝 0)) :
    IsCompactOperator Tp := by
  have hp_top : p ≠ ∞ := (hp2.trans ENNReal.ofNat_lt_top).ne
  have hr_top : r ≠ ∞ := ((hrp.trans hp2).trans ENNReal.ofNat_lt_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨θ, hθ, hpθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo hr0 ⟨hrp, hp2⟩
  exact isCompactOperator_of_interp_two hp_top hr_top hθ hpθ hTr hTp ha

/-- **Riesz–Thorin outer-exponent compactness criterion above `2` (`2 < p < r < ∞`)**: if `a_n → 0`
and `a` induces a bounded Walsh multiplier on `L^r[0, 1]` for some `2 < p < r < ∞`, then any
bounded Walsh multiplier on `L^p[0, 1]` with symbol `a` is compact. -/
theorem isCompactOperator_of_isWalshMultiplier_outer_gt_two {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp2 : 2 < p) (hpr : p < r) (hr_top : r ≠ ∞) {a : ℕ → ℂ}
    {Tr : Lp ℂ r unitIntervalVolume →L[ℂ] Lp ℂ r unitIntervalVolume}
    {Tp : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hTr : IsWalshMultiplier a Tr) (hTp : IsWalshMultiplier a Tp)
    (ha : Tendsto a atTop (𝓝 0)) :
    IsCompactOperator Tp := by
  have hp_top : p ≠ ∞ := (hpr.trans (lt_top_iff_ne_top.mpr hr_top)).ne
  obtain ⟨θ', hθ', hpθ'⟩ := TauCeti.exists_inv_eq_of_mem_Ioo two_ne_zero ⟨hp2, hpr⟩
  let θ : ℝ := 1 - θ'
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ'.2, sub_lt_self 1 hθ'.1⟩
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    have hsub : 1 - θ = θ' := by dsimp only [θ]; ring
    rw [hsub, add_comm]
    exact hpθ'
  exact isCompactOperator_of_interp_two hp_top hr_top hθ hpθ hTr hTp ha

end RepairedSufficiency

end Papers.arxiv_2602_22844

end
