/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2607_08670.GibbsEstimators

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Dimensional Gamma Bounds, Remainder Rates, and Concrete Witnesses

Formalization of the dimensional Gamma-ratio inequalities and asymptotics, geometric-square-root
sequence remainder bounds, nonnegative orthant corner exactness, and separable weakly convex
nonsmooth witness from Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for
stochastic proximal and projection estimators via radial dominance* (`arXiv:2607.08670`,
`Rate.tex`, standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2607.08670».Gamma_half_add_one_div_Gamma_half_le`,
  `sqrt_two_div_mul_Gamma_ratio_le`, `tendsto_Gamma_ratio_div_sqrt`.
- `Papers.«arxiv-2607.08670».rateRemainderSum`,
  `rateRemainderSum_isBigO_rpow_of_isBigO_rpow`, `rateRemainderSum_isBigO_max_of_isBigO_pow`.
- `Papers.«arxiv-2607.08670».nonnegOrthant`, `isotropicGaussian_zero_nonnegOrthant`,
  `projEstimator_nonnegOrthant_zero_apply`, `norm_projEstimator_sub_nearestPointProj_nonnegOrthant`.
- `Papers.«arxiv-2607.08670».fSep`, `isProperPotential_fSep`, `lowerSemicontinuous_fSep`,
  `isWeakConvexEReal_fSep`, `interior_dom_fSep_nonempty`, `not_isWeakConvexEReal_zero_fSep`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`):

- Dimensional dependence remark (`\label{fig:gamma-ratio-vs-sqrtn}`, Section 5, lines 1037–1043)
  and proof of `\label{TeoConverAlg}`(ii) (line 1450): `Gamma_half_add_one_div_Gamma_half_le`,
  `sqrt_two_div_mul_Gamma_ratio_le`, `tendsto_Gamma_ratio_div_sqrt`.
- `\label{LemmaRates}` (Section 6.2, lines 1478–1495): `rateRemainderSum`,
  `rateRemainderSum_isBigO_rpow_of_isBigO_rpow`, `rateRemainderSum_isBigO_max_of_isBigO_pow`.
- `\label{numerics}` (`\label{fig:rate}`, Section 7.1, lines 1544–1546): `nonnegOrthant`,
  `projEstimator_nonnegOrthant_zero_apply`, `norm_projEstimator_sub_nearestPointProj_nonnegOrthant`.
- Weakly convex separable example (Section 7.3, lines 1602–1604): `fSep`, `isWeakConvexEReal_fSep`,
  `not_isWeakConvexEReal_zero_fSep`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Section 5: Dimensional Dependence and Wendel Gamma Bounds -/

section DimensionalGammaBounds

/-- Wendel upper bound for the radial Gaussian ratio: for `1 ≤ n`,
`Γ((n + 1)/2) / Γ(n/2) ≤ √(n/2)`. -/
theorem Gamma_half_add_one_div_Gamma_half_le {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) / 2) := by
  have hx : 0 < (n : ℝ) / 2 := by positivity
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := Real.Gamma_add_div_Gamma_le_rpow hx hs
  rw [show (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) + 1) / 2 by ring, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Explicit dimension-dependent upper bound: for `1 ≤ n`, `0 < δ`, `0 < μ`,
`√(2δ/μ) * Γ((n + 1)/2) / Γ(n/2) ≤ √(nδ/μ)`. -/
theorem sqrt_two_div_mul_Gamma_ratio_le {n : ℕ} (hn : 1 ≤ n) {δ μ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) :
    Real.sqrt (2 * δ / μ) * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2) ≤
      Real.sqrt ((n : ℝ) * δ / μ) := by
  calc Real.sqrt (2 * δ / μ) * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)
      = Real.sqrt (2 * δ / μ) *
          (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) := by ring
    _ ≤ Real.sqrt (2 * δ / μ) * Real.sqrt ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Gamma_half_add_one_div_Gamma_half_le hn) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 * δ / μ) * ((n : ℝ) / 2)) :=
        (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * δ / μ) _).symm
    _ = Real.sqrt ((n : ℝ) * δ / μ) := by congr 1; ring

/-- Asymptotic equivalence `Γ((n + 1)/2) / Γ(n/2) ~ √(n/2)` as `n → ∞`. -/
theorem tendsto_Gamma_ratio_div_sqrt :
    Tendsto
      (fun n : ℕ ↦
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) / Real.sqrt ((n : ℝ) / 2))
      atTop (𝓝 1) := by
  have h_lower : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) ≤
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) / Real.sqrt ((n : ℝ) / 2) := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    set x : ℝ := (n : ℝ) / 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hlow := Real.mul_rpow_le_Gamma_add_div_Gamma (s := 1 / 2) hx ⟨by norm_num, by norm_num⟩
    rw [show x + 1 / 2 = ((n : ℝ) + 1) / 2 by dsimp [x]; ring] at hlow
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hlow hsq_pos.le)
    have hsqrt_x : x / Real.sqrt x = Real.sqrt x := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hx.le]
    have hrpow : (((n : ℝ) + 1) / 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (x + 1 / 2))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        show ((n : ℝ) + 1) / 2 = x + 1 / 2 by dsimp [x]; ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    calc Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))
        = Real.sqrt (x / (x + 1 / 2)) := by congr 1; dsimp [x]; field_simp
      _ = Real.sqrt x / Real.sqrt (x + 1 / 2) := Real.sqrt_div hx.le _
      _ = (x / Real.sqrt x) * (Real.sqrt (x + 1 / 2))⁻¹ := by rw [hsqrt_x, div_eq_mul_inv]
      _ = (x * (((n : ℝ) + 1) / 2) ^ ((1 / 2 : ℝ) - 1)) / Real.sqrt x := by rw [hrpow]; ring
  have h_upper : ∀ᶠ n : ℕ in atTop,
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) /
        Real.sqrt ((n : ℝ) / 2) ≤ 1 := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
      (Gamma_half_add_one_div_Gamma_half_le hn)⟩
  have h_lim_arg : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (1 + ((n : ℝ))⁻¹)⁻¹) =ᶠ[atTop]
        fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [Filter.EventuallyEq, eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      field_simp [hn0]
    refine Tendsto.congr' heq ?_
    have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hsum.inv₀ one_ne_zero
  have h_lim_lower : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h_lim_arg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lower tendsto_const_nhds h_lower h_upper

end DimensionalGammaBounds

/-! ### Section 6.2: Sequence Convergence Rates (`LemmaRates`) -/

section SequenceRates

/-- Remainder sum `S_k := ∑_{i=0}^{k-1} q^{k - 1 - i} √(δ_i)`. -/
@[expose] noncomputable def rateRemainderSum (q : ℝ) (δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * Real.sqrt (δ i)

/-- Definitional unfolding of `rateRemainderSum`. -/
theorem rateRemainderSum_def (q : ℝ) (δ : ℕ → ℝ) :
    rateRemainderSum q δ = fun k ↦ ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * Real.sqrt (δ i) :=
  rfl

/-- Pointwise evaluation of `rateRemainderSum`. -/
@[simp, grind =]
theorem rateRemainderSum_apply (q : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    rateRemainderSum q δ k = ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * Real.sqrt (δ i) :=
  rfl

/-- `rateRemainderSum q δ k` is nonnegative whenever `0 ≤ q`. -/
theorem rateRemainderSum_nonneg {q : ℝ} (hq : 0 ≤ q) (δ : ℕ → ℝ) (k : ℕ) :
    0 ≤ rateRemainderSum q δ k := by
  rw [rateRemainderSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq _) (Real.sqrt_nonneg _)

private lemma sum_range_pow_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ (n - 1 - i) ≤ (1 - q)⁻¹ := by
  rw [Finset.sum_range_reflect (fun i ↦ q ^ i) n, geom_sum_eq hq1.ne, div_eq_mul_inv]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrew : (q ^ n - 1) * (q - 1)⁻¹ = (1 - q ^ n) * (1 - q)⁻¹ := by
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    field_simp [hq1_ne, h1q.ne']
    ring
  rw [hrew]
  refine (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h1q.le)).trans_eq (one_mul _)
  linarith [pow_nonneg hq0 n]

private lemma sum_range_half_pow_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) ≤ q ^ (k - k / 2) * (1 - q)⁻¹ := by
  have heq : ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) =
      q ^ (k - k / 2) * ∑ i ∈ Finset.range (k / 2), q ^ (k / 2 - 1 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k / 2 := Finset.mem_range.mp hi
    have hdiv_le : k / 2 ≤ k := Nat.div_le_self k 2
    rw [show k - 1 - i = (k - k / 2) + (k / 2 - 1 - i) by omega, pow_add]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sum_range_pow_sub_le hq0 hq1 (k / 2)) (pow_nonneg hq0 _)

private lemma exists_sqrt_global_bound_of_eventually_le {δ : ℕ → ℝ} {M : ℝ} {N₀ : ℕ}
    (hδM : ∀ k, N₀ ≤ k → δ k ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, Real.sqrt (δ i) ≤ B := by
  let S : Finset ℝ := (Finset.range N₀).image (fun i ↦ Real.sqrt (δ i))
  refine ⟨max (Real.sqrt M) (S.fold max 0 id), le_trans (Real.sqrt_nonneg _) (le_max_left _ _),
    fun i ↦ ?_⟩
  by_cases hi : i < N₀
  · have hmem : Real.sqrt (δ i) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    have hle : Real.sqrt (δ i) ≤ S.fold max 0 id := by
      revert hmem
      generalize S = S'
      intro hmem
      induction S' using Finset.induction_on with
      | empty => simp at hmem
      | @insert x s hx ih =>
        rw [Finset.fold_insert hx]
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact le_max_left _ _
        · exact (ih hs).trans (le_max_right _ _)
    exact hle.trans (le_max_right _ _)
  · exact (Real.sqrt_le_sqrt (hδM i (not_lt.mp hi))).trans (le_max_left _ _)

private lemma eventually_pow_half_le_rpow_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ) :
    ∀ᶠ k : ℕ in atTop, q ^ (k - k / 2) ≤ (k : ℝ) ^ (-r / 2) := by
  set a : ℝ := -Real.log q
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq0 hq1)
  set m : ℕ := Nat.ceil (r / 2)
  have htend : Tendsto
      (fun k : ℕ ↦ (2 / a) ^ m * (((a / 2) * (k : ℝ)) ^ m * Real.exp (-((a / 2) * (k : ℝ)))))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : 0 < a / 2))
    simpa using h1.const_mul ((2 / a) ^ m)
  filter_upwards [htend.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop 1] with k hk hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hhalf : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
    have hcast : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * (k - k / 2) by omega)
    linarith
  have hq_exp : q ^ (k - k / 2) ≤ Real.exp (-((a / 2) * (k : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
    exact Real.exp_le_exp.mpr (by dsimp [a]; nlinarith)
  have hpow_le : (k : ℝ) ^ (r / 2) ≤ (k : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (Nat.le_ceil (r / 2))
  have hk_mul : (k : ℝ) ^ m * Real.exp (-((a / 2) * (k : ℝ))) =
      (2 / a) ^ m * (((a / 2) * (k : ℝ)) ^ m * Real.exp (-((a / 2) * (k : ℝ)))) := by
    rw [← mul_assoc, ← mul_pow]
    have ha_ne : a ≠ 0 := ha.ne'
    rw [show 2 / a * (a / 2 * (k : ℝ)) = (k : ℝ) by field_simp [ha_ne]]
  have hprod : q ^ (k - k / 2) * (k : ℝ) ^ (r / 2) ≤ 1 := by
    calc q ^ (k - k / 2) * (k : ℝ) ^ (r / 2)
        = (k : ℝ) ^ (r / 2) * q ^ (k - k / 2) := mul_comm _ _
      _ ≤ (k : ℝ) ^ m * Real.exp (-((a / 2) * (k : ℝ))) :=
          mul_le_mul hpow_le hq_exp (pow_nonneg hq0.le _) (pow_nonneg hk_pos.le _)
      _ = (2 / a) ^ m * (((a / 2) * (k : ℝ)) ^ m * Real.exp (-((a / 2) * (k : ℝ)))) := hk_mul
      _ ≤ 1 := hk
  refine ((le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mpr hprod).trans_eq ?_
  rw [one_div, ← Real.rpow_neg hk_pos.le]; congr 1; ring

private lemma rateRemainderSum_split_half (q : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    rateRemainderSum q δ k =
      (∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * Real.sqrt (δ i)) +
        ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i) := by
  rw [rateRemainderSum_apply]
  exact (Finset.sum_range_add_sum_Ico (fun i ↦ q ^ (k - 1 - i) * Real.sqrt (δ i))
    (Nat.div_le_self k 2)).symm

private lemma sum_range_half_mul_sqrt_le {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hB0 : 0 ≤ B)
    {δ : ℕ → ℝ} (hB : ∀ i, Real.sqrt (δ i) ≤ B) (k : ℕ) :
    ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * Real.sqrt (δ i) ≤
      B * (1 - q)⁻¹ * q ^ (k - k / 2) := by
  calc ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * Real.sqrt (δ i)
      ≤ ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB i) (pow_nonneg hq0 _)
    _ = B * ∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ B * (q ^ (k - k / 2) * (1 - q)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_range_half_pow_sub_le hq0 hq1 k) hB0
    _ = B * (1 - q)⁻¹ * q ^ (k - k / 2) := by ring

private lemma sum_Ico_half_mul_sqrt_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hM0 : 0 ≤ M)
    {δ : ℕ → ℝ} {k : ℕ} (hM : ∀ i ∈ Finset.Ico (k / 2) k, Real.sqrt (δ i) ≤ M) :
    ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i) ≤ M * (1 - q)⁻¹ := by
  calc ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i)
      ≤ ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * M :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hM i hi) (pow_nonneg hq0 _)
    _ = M * ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ M * ∑ i ∈ Finset.range k, q ^ (k - 1 - i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
          (fun i _ _ ↦ pow_nonneg hq0 _)) hM0
    _ ≤ M * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (sum_range_pow_sub_le hq0 hq1 k) hM0

/-- Polynomial decay of the geometric-square-root remainder sum: if `q ∈ (0, 1)`, `δ k ≥ 0`,
`r > 0`, and `δ = O(k^{-r})`, then `S_k = ∑_{i=0}^{k-1} q^{k-1-i} √(δ_i) = O(k^{-r/2})`. -/
theorem rateRemainderSum_isBigO_rpow_of_isBigO_rpow {q r : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hO : δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-r))) :
    rateRemainderSum q δ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-r / 2)) := by
  rcases hq with ⟨hq0, hq1⟩
  obtain ⟨C, hCpos, hCev⟩ := Asymptotics.isBigO_iff'.mp hO
  rw [eventually_atTop] at hCev
  obtain ⟨N₀, hN₀⟩ := hCev
  set N₁ : ℕ := max N₀ 1
  have hδM : ∀ k, N₁ ≤ k → δ k ≤ C := fun k hk ↦ by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr ((le_max_right _ _).trans hk)
    have hnorm := hN₀ k ((le_max_left _ _).trans hk)
    rw [Real.norm_of_nonneg (hδ k),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hnorm
    have hrpow_le : (k : ℝ) ^ (-r) ≤ 1 := by
      rw [← Real.one_rpow (-r)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one hk_ge1 (by linarith)
    exact hnorm.trans (mul_le_of_le_one_right hCpos.le hrpow_le)
  obtain ⟨B, hB0, hB⟩ := exists_sqrt_global_bound_of_eventually_le hδM
  rw [Asymptotics.isBigO_iff]
  refine ⟨B * (1 - q)⁻¹ + Real.sqrt C * (4 : ℝ) ^ (r / 2) * (1 - q)⁻¹, ?_⟩
  filter_upwards [eventually_pow_half_le_rpow_neg hq0 hq1 r,
    eventually_ge_atTop (2 * N₁ + 2)] with k hpow_le hk_large
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (rateRemainderSum_nonneg hq0.le δ k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), rateRemainderSum_split_half]
  have hA : (∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * Real.sqrt (δ i)) ≤
      B * (1 - q)⁻¹ * (k : ℝ) ^ (-r / 2) :=
    (sum_range_half_mul_sqrt_le hq0.le hq1 hB0 hB k).trans
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hB0 (inv_nonneg.mpr h1q.le)))
  have hB_term : (∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i)) ≤
      Real.sqrt C * (4 : ℝ) ^ (r / 2) * (1 - q)⁻¹ * (k : ℝ) ^ (-r / 2) := by
    have hkdiv_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
      have hcast : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ 4 * (k / 2) by omega)
      linarith
    have hkdiv_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : ∀ i ∈ Finset.Ico (k / 2) k,
        Real.sqrt (δ i) ≤ Real.sqrt C * (4 : ℝ) ^ (r / 2) * (k : ℝ) ^ (-r / 2) := by
      intro i hi
      have hnorm := hN₀ i (by have := (Finset.mem_Ico.mp hi).1; omega)
      rw [Real.norm_of_nonneg (hδ i),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _)] at hnorm
      have hsq : Real.sqrt (δ i) ≤ Real.sqrt C * (i : ℝ) ^ (-r / 2) := by
        have hsqrt := Real.sqrt_le_sqrt hnorm
        rw [Real.sqrt_mul hCpos.le] at hsqrt
        refine hsqrt.trans_eq ?_
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg i)]; congr 1; ring
      have hi_rpow : (i : ℝ) ^ (-r / 2) ≤ ((k / 2 : ℕ) : ℝ) ^ (-r / 2) :=
        Real.rpow_le_rpow_of_nonpos hkdiv_pos (by exact_mod_cast (Finset.mem_Ico.mp hi).1)
          (by linarith)
      have hhalf_rpow : ((k / 2 : ℕ) : ℝ) ^ (-r / 2) ≤ (4 : ℝ) ^ (r / 2) * (k : ℝ) ^ (-r / 2) := by
        refine (Real.rpow_le_rpow_of_nonpos (div_pos hk_pos (by norm_num)) hkdiv_ge
          (by linarith)).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hk_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          show -(-r / 2) = r / 2 by ring, mul_comm]
      calc Real.sqrt (δ i) ≤ Real.sqrt C * (i : ℝ) ^ (-r / 2) := hsq
        _ ≤ Real.sqrt C * ((4 : ℝ) ^ (r / 2) * (k : ℝ) ^ (-r / 2)) :=
            mul_le_mul_of_nonneg_left (hi_rpow.trans hhalf_rpow) (Real.sqrt_nonneg _)
        _ = Real.sqrt C * (4 : ℝ) ^ (r / 2) * (k : ℝ) ^ (-r / 2) := by ring
    exact (sum_Ico_half_mul_sqrt_le hq0.le hq1 (by positivity) hsqrt_le).trans_eq (by ring)
  linarith

/-- Geometric decay of the geometric-square-root remainder sum: if `q, p ∈ (0, 1)`, `δ k ≥ 0`,
and `δ = O(p^k)`, then `S_k = ∑_{i=0}^{k-1} q^{k-1-i} √(δ_i) = O(max (p^{k/4}) (q^{k/2}))`. -/
theorem rateRemainderSum_isBigO_max_of_isBigO_pow {q p : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hO : δ =O[atTop] (fun k : ℕ ↦ p ^ k)) :
    rateRemainderSum q δ =O[atTop] (fun k : ℕ ↦ max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2))) := by
  rcases hq with ⟨hq0, hq1⟩
  rcases hp with ⟨hp0, hp1⟩
  obtain ⟨C, hCpos, hCev⟩ := Asymptotics.isBigO_iff'.mp hO
  rw [eventually_atTop] at hCev
  obtain ⟨N₀, hN₀⟩ := hCev
  have hδM : ∀ k, N₀ ≤ k → δ k ≤ C := fun k hk ↦ by
    have hnorm := hN₀ k hk
    rw [Real.norm_of_nonneg (hδ k), Real.norm_of_nonneg (pow_nonneg hp0.le k)] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right hCpos.le (pow_le_one₀ hp0.le hp1.le))
  obtain ⟨B, hB0, hB⟩ := exists_sqrt_global_bound_of_eventually_le hδM
  rw [Asymptotics.isBigO_iff]
  refine ⟨B * (1 - q)⁻¹ + Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * (1 - q)⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N₀)] with k hk_large
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.norm_of_nonneg (rateRemainderSum_nonneg hq0.le δ k),
    Real.norm_of_nonneg (le_max_of_le_left (Real.rpow_nonneg hp0.le _)),
    rateRemainderSum_split_half]
  have hq_half : q ^ (k - k / 2) ≤ q ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
    have hcast : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * (k - k / 2) by omega)
    linarith
  have hA : (∑ i ∈ Finset.range (k / 2), q ^ (k - 1 - i) * Real.sqrt (δ i)) ≤
      B * (1 - q)⁻¹ * max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2)) :=
    (sum_range_half_mul_sqrt_le hq0.le hq1 hB0 hB k).trans
      (mul_le_mul_of_nonneg_left (hq_half.trans (le_max_right _ _))
        (mul_nonneg hB0 (inv_nonneg.mpr h1q.le)))
  have hB_term : (∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i)) ≤
      Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * (1 - q)⁻¹ *
        max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2)) := by
    have hsqrt_le : ∀ i ∈ Finset.Ico (k / 2) k,
        Real.sqrt (δ i) ≤ Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * p ^ ((k : ℝ) / 4) := by
      intro i hi
      have hi_ge := (Finset.mem_Ico.mp hi).1
      have hnorm := hN₀ i (by omega)
      rw [Real.norm_of_nonneg (hδ i), Real.norm_of_nonneg (pow_nonneg hp0.le i)] at hnorm
      have hsq : Real.sqrt (δ i) ≤ Real.sqrt C * p ^ ((i : ℝ) / 2) := by
        have hsqrt := Real.sqrt_le_sqrt hnorm
        rw [Real.sqrt_mul hCpos.le] at hsqrt
        refine hsqrt.trans_eq ?_
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
      have hexp_ge : (k : ℝ) / 4 - 1 / 4 ≤ (i : ℝ) / 2 := by
        have hcast : (k : ℝ) ≤ 2 * (i : ℝ) + 1 := by exact_mod_cast (show k ≤ 2 * i + 1 by omega)
        linarith
      have hp_le : p ^ ((i : ℝ) / 2) ≤ p ^ (-(1 / 4 : ℝ)) * p ^ ((k : ℝ) / 4) := by
        refine (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hexp_ge).trans_eq ?_
        rw [show (k : ℝ) / 4 - 1 / 4 = -(1 / 4 : ℝ) + (k : ℝ) / 4 by ring, Real.rpow_add hp0]
      calc Real.sqrt (δ i) ≤ Real.sqrt C * p ^ ((i : ℝ) / 2) := hsq
        _ ≤ Real.sqrt C * (p ^ (-(1 / 4 : ℝ)) * p ^ ((k : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hp_le (Real.sqrt_nonneg _)
        _ = Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * p ^ ((k : ℝ) / 4) := by ring
    calc ∑ i ∈ Finset.Ico (k / 2) k, q ^ (k - 1 - i) * Real.sqrt (δ i)
        ≤ Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * p ^ ((k : ℝ) / 4) * (1 - q)⁻¹ :=
          sum_Ico_half_mul_sqrt_le hq0.le hq1 (by positivity) hsqrt_le
      _ = Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * (1 - q)⁻¹ * p ^ ((k : ℝ) / 4) := by ring
      _ ≤ Real.sqrt C * p ^ (-(1 / 4 : ℝ)) * (1 - q)⁻¹ *
            max (p ^ ((k : ℝ) / 4)) (q ^ ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  linarith

end SequenceRates

/-! ### Section 7.1: Orthant Corner Exactness -/

section OrthantCorner

/-- Nonnegative orthant `{y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ y i}`. -/
@[expose] def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ y i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ y i} :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ y i :=
  Iff.rfl

/-- `nonnegOrthant n` is nonempty (`0 ∈ nonnegOrthant n`). -/
theorem nonnegOrthant_nonempty (n : ℕ) : (nonnegOrthant n).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `nonnegOrthant n` is closed. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y i} := by
    ext y; simp [mem_nonnegOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- `nonnegOrthant n` is convex. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `nonnegOrthant n` has nonempty interior (containing the all-ones vector). -/
theorem interior_nonnegOrthant_nonempty (n : ℕ) : (interior (nonnegOrthant n)).Nonempty := by
  set x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ 1, fun y hy i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩⟩
  have hdist : dist y x₀ < 1 := Metric.mem_ball.mp hy
  have hcoord : |y i - 1| ≤ dist y x₀ := by
    simpa [x₀, Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (y - x₀) i
  linarith [(abs_sub_lt_iff.mp (hcoord.trans_lt hdist)).2]

/-- The nearest-point projection of `0` onto `nonnegOrthant n` is `0`. -/
theorem nearestPointProj_nonnegOrthant_zero (n : ℕ) :
    Metric.nearestPointProj (nonnegOrthant n) 0 = 0 :=
  Metric.nearestPointProj_of_mem (fun _ ↦ le_rfl)

private lemma gaussianReal_zero_one_singleton_zero :
    ProbabilityTheory.gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero {0}]; simp

private lemma gaussianReal_zero_one_Ici_zero :
    ProbabilityTheory.gaussianReal 0 1 (Set.Ici 0) = (2 : ℝ≥0∞)⁻¹ := by
  have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hIic_eq : ProbabilityTheory.gaussianReal 0 1 (Set.Iic 0) =
      ProbabilityTheory.gaussianReal 0 1 (Set.Ici 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici 0 = Set.Iic (0 : ℝ) := by ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ici, hneg]
  have hIio_eq : ProbabilityTheory.gaussianReal 0 1 (Set.Iio 0) =
      ProbabilityTheory.gaussianReal 0 1 (Set.Iic 0) := by
    have hU : Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) = Set.Iic 0 := by ext x; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [Set.mem_singleton_iff] at hx2; linarith [Set.mem_Iio.mp hx1]
    rw [← hU, measure_union hdisj (measurableSet_singleton 0), gaussianReal_zero_one_singleton_zero,
      add_zero]
  have huniv : ProbabilityTheory.gaussianReal 0 1 Set.univ =
      ProbabilityTheory.gaussianReal 0 1 (Set.Ici 0) +
        ProbabilityTheory.gaussianReal 0 1 (Set.Iio 0) := by
    have hU : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := by ext x; simp
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Ici.mp hx1, Set.mem_Iio.mp hx2]
    rw [← hU, measure_union hdisj measurableSet_Iio]
  rw [measure_univ, hIio_eq, hIic_eq, ← mul_two] at huniv
  exact ENNReal.eq_inv_of_mul_eq_one_left huniv.symm

private lemma isotropicGaussian_zero_eq_map_pi (n : ℕ) (δ : ℝ) :
    isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z) := by
  rw [isotropicGaussian_def, ← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Exact Gaussian probability of the nonnegative orthant centered at `0` for `0 < δ`:
`(isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ) (nonnegOrthant n) = (2 : ℝ≥0∞)⁻¹ ^ n`. -/
theorem isotropicGaussian_zero_nonnegOrthant (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ) (nonnegOrthant n) =
      (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hpre : (fun z : Fin n → ℝ ↦
        (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z) ⁻¹' nonnegOrthant n =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, zero_add, mem_nonnegOrthant_iff, PiLp.smul_apply,
      smul_eq_mul, Set.mem_univ_pi, Set.mem_Ici]
    exact forall_congr' fun i ↦ mul_nonneg_iff_of_pos_left hs
  rw [isotropicGaussian_zero_eq_map_pi,
    Measure.map_apply (by fun_prop) (isClosed_nonnegOrthant n).measurableSet, hpre, Measure.pi_pi]
  simp [gaussianReal_zero_one_Ici_zero]

private lemma integral_Ici_zero_id_gaussianReal :
    ∫ x in Set.Ici (0 : ℝ), x ∂(ProbabilityTheory.gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hIoi_eq :
      (ProbabilityTheory.gaussianReal 0 1).restrict (Set.Ici 0) =
        (ProbabilityTheory.gaussianReal 0 1).restrict (Set.Ioi 0) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · have hsub : Set.Ici (0 : ℝ) \ Set.Ioi 0 = ({0} : Set ℝ) := by ext x; simp
      rw [hsub, gaussianReal_zero_one_singleton_zero]
    · have hsub : Set.Ioi (0 : ℝ) \ Set.Ici 0 = ∅ := by ext x; simp
      rw [hsub, measure_empty]
  have hinter :
      ∫ x in Set.Ici (0 : ℝ), x ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x * x := by
    rw [hIoi_eq, ← integral_indicator measurableSet_Ioi,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x •
          (Set.Ioi 0).indicator (fun t : ℝ ↦ t) x) =
        (Set.Ioi 0).indicator fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * x := by
      ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [hx, smul_eq_mul]
    rw [heq, integral_indicator measurableSet_Ioi]
  have hpdf : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by
    ext x; rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]; ring
  rw [hinter, hpdf, integral_const_mul]
  have hint_half : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
        simpa [mul_comm] using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
      have h2 := h1.exp.neg
      change HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (-(Real.exp (-x ^ 2 / 2) * -x)) x at h2
      exact h2.congr_deriv (by ring)
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)
      have hexp' : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
        simpa only [neg_div] using hexp
      simpa using hexp'.neg
    simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun x hx ↦ mul_nonneg (Set.mem_Ioi.mp hx).le (Real.exp_pos _).le) htend
  rw [hint_half, mul_one]

/-- Coordinatewise exactness at the corner `0` of `nonnegOrthant n`: for `0 < δ` and every
`i : Fin n`, `projEstimator (nonnegOrthant n) δ 0 i = √(2δ / π)`. -/
theorem projEstimator_nonnegOrthant_zero_apply (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    projEstimator (nonnegOrthant n) δ 0 i = Real.sqrt (2 * δ / Real.pi) := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ) := by
    rw [isotropicGaussian_def]
    have hgauss : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      (ProbabilityTheory.IsGaussian.hasGaussianLaw_id).integrable
    have hmap_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n)) +
        Real.sqrt δ • z) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      convert hgauss.smul (Real.sqrt δ) using 1
      ext z; simp
    exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr hmap_int
  have hproj_int :
      (projEstimator (nonnegOrthant n) δ 0) i =
        ((isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ (nonnegOrthant n)).toReal)⁻¹ *
          ∫ y in nonnegOrthant n, y i ∂(isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ) := by
    rw [projEstimator_def, PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_id.integrableOn).symm
  have hmeas_orth : MeasurableSet (nonnegOrthant n) := (isClosed_nonnegOrthant n).measurableSet
  have hmeas_ind :
      AEStronglyMeasurable
        ((nonnegOrthant n).indicator (fun y : EuclideanSpace ℝ (Fin n) ↦ y i))
        ((Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
          (fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.indicator
      hmeas_orth).aestronglyMeasurable
  have hnum :
      (∫ y in nonnegOrthant n, y i ∂(isotropicGaussian (EuclideanSpace ℝ (Fin n)) 0 δ)) =
        Real.sqrt δ * ((1 / 2 : ℝ) ^ (n - 1) * (Real.sqrt (2 * Real.pi))⁻¹) := by
    rw [← integral_indicator hmeas_orth, isotropicGaussian_zero_eq_map_pi,
      integral_map (by fun_prop) hmeas_ind]
    have hpre :
        (fun z : Fin n → ℝ ↦
          (nonnegOrthant n).indicator (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
            ((0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z)) =
        fun z : Fin n → ℝ ↦
          Real.sqrt δ * ∏ j : Fin n,
            (if j = i then (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t) (z j)
              else (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z j)) := by
      ext z
      by_cases hz : ∀ j : Fin n, 0 ≤ z j
      · have hmem : (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z ∈
            nonnegOrthant n := fun j ↦ by
          simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg hs.le (hz j)
        rw [Set.indicator_of_mem hmem]
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp [hz i]
        · intro j _ hji; simp [hji, hz j]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · push Not at hz
        obtain ⟨j₀, hj₀⟩ := hz
        have hnot : (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt δ • WithLp.toLp 2 z ∉
            nonnegOrthant n := fun hmem ↦ by
          have hpos : 0 ≤ Real.sqrt δ * z j₀ := by simpa using hmem j₀
          exact absurd ((mul_nonneg_iff_of_pos_left hs).mp hpos) (not_le.mpr hj₀)
        rw [Set.indicator_of_notMem hnot]
        have hprod0 : (∏ j : Fin n,
            (if j = i then (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t) (z j)
              else (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z j))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          by_cases hji : j₀ = i
          · subst hji; simp [not_le.mpr hj₀]
          · simp [hji, not_le.mpr hj₀]
        rw [hprod0, mul_zero]
    rw [hpre, integral_const_mul]
    congr 1
    let g : Fin n → ℝ → ℝ := fun j x ↦
      if j = i then (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t) x
      else (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
    change (∫ a : Fin n → ℝ, ∏ j : Fin n, g j (a j)
        ∂Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have hprod_split :
        (∏ j : Fin n, ∫ x : ℝ, g j x ∂ProbabilityTheory.gaussianReal 0 1) =
          (∫ x : ℝ, (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t) x
              ∂ProbabilityTheory.gaussianReal 0 1) *
            ∏ j ∈ Finset.univ.erase i,
              ∫ x : ℝ, (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
                ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine congrArg₂ (· * ·) (by simp [g]) (Finset.prod_congr rfl fun j hj ↦ ?_)
      simp [g, (Finset.mem_erase.mp hj).1]
    rw [hprod_split, mul_comm ((1 / 2 : ℝ) ^ (n - 1)), integral_indicator measurableSet_Ici,
      integral_Ici_zero_id_gaussianReal]
    congr 1
    have heach :
        (∫ x : ℝ, (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
            ∂ProbabilityTheory.gaussianReal 0 1) = (1 / 2 : ℝ) := by
      rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, gaussianReal_zero_one_Ici_zero]
      norm_num
    simp [heach, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hproj_int, isotropicGaussian_zero_nonnegOrthant n hδ, hnum, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div (a := (2 : ℝ))]
  have hpow : ((1 / 2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) ^ (n - 1) = 2 := by
    rw [show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel i.pos]]
    have hne : (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hne]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc ((1 / 2 : ℝ) ^ n)⁻¹ *
        (Real.sqrt δ * ((1 / 2 : ℝ) ^ (n - 1) * (Real.sqrt (2 * Real.pi))⁻¹))
      = (((1 / 2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) ^ (n - 1)) *
          (Real.sqrt δ / Real.sqrt (2 * Real.pi)) := by rw [div_eq_mul_inv]; ring
    _ = Real.sqrt 4 * (Real.sqrt δ / Real.sqrt (2 * Real.pi)) := by rw [hpow, h4]
    _ = Real.sqrt (4 * (δ / (2 * Real.pi))) := by
        rw [← Real.sqrt_div hδ.le (2 * Real.pi), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ = Real.sqrt (2 * δ / Real.pi) := by congr 1; ring

/-- Exact corner bias norm for projection onto `nonnegOrthant n` at `x = 0` (`0 < δ`):
`‖projEstimator (nonnegOrthant n) δ 0 - Metric.nearestPointProj (nonnegOrthant n) 0‖ = √(2nδ / π)`.
-/
theorem norm_projEstimator_sub_nearestPointProj_nonnegOrthant (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ‖projEstimator (nonnegOrthant n) δ 0 - Metric.nearestPointProj (nonnegOrthant n) 0‖ =
      Real.sqrt (2 * (n : ℝ) * δ / Real.pi) := by
  rw [nearestPointProj_nonnegOrthant_zero, sub_zero]
  have hsq : ‖projEstimator (nonnegOrthant n) δ 0‖ ^ 2 = 2 * (n : ℝ) * δ / Real.pi := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ i : Fin n, ‖(projEstimator (nonnegOrthant n) δ 0) i‖ ^ 2 = 2 * δ / Real.pi :=
      fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs, projEstimator_nonnegOrthant_zero_apply n hδ i,
          Real.sq_sqrt (by positivity [Real.pi_pos])]
    simp only [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

end OrthantCorner

/-! ### Section 7.3: Weakly Convex Separable Witness -/

section WeaklyConvexSeparableWitness

/-- Separable weakly convex nonsmooth witness
`f(y) = ∑_{i=1}^n (τ |y_i| - (ρ / 2) y_i^2)` valued in `EReal`. -/
@[expose] noncomputable def fSep (n : ℕ) (τ ρ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, (τ * |y i| - (ρ / 2) * y i ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `fSep`. -/
theorem fSep_def (n : ℕ) (τ ρ : ℝ) :
    fSep n τ ρ = fun y : EuclideanSpace ℝ (Fin n) ↦
      ((∑ i : Fin n, (τ * |y i| - (ρ / 2) * y i ^ 2) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `fSep`. -/
@[simp, grind =]
theorem fSep_apply (n : ℕ) (τ ρ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    fSep n τ ρ y = ((∑ i : Fin n, (τ * |y i| - (ρ / 2) * y i ^ 2) : ℝ) : EReal) :=
  rfl

/-- `fSep` never takes the value `⊤`. -/
theorem fSep_ne_top (n : ℕ) (τ ρ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : fSep n τ ρ y ≠ ⊤ :=
  EReal.coe_ne_top _

/-- `fSep` never takes the value `⊥`. -/
theorem fSep_ne_bot (n : ℕ) (τ ρ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : fSep n τ ρ y ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `fSep` is a proper extended-real potential. -/
theorem isProperPotential_fSep (n : ℕ) (τ ρ : ℝ) :
    VariationalAnalysis.IsProperPotential (fSep n τ ρ) :=
  ⟨fSep_ne_bot n τ ρ, 0, fSep_ne_top n τ ρ 0⟩

/-- `fSep` is continuous as a map to `EReal`, and in particular lower semicontinuous. -/
theorem lowerSemicontinuous_fSep (n : ℕ) (τ ρ : ℝ) :
    LowerSemicontinuous (fSep n τ ρ) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (τ * |y i| - (ρ / 2) * y i ^ 2)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      exact ((continuous_const.mul hcoord.abs).sub (continuous_const.mul (hcoord.pow 2))).add ih
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- For `0 ≤ τ`, `fSep n τ ρ` is `ρ`-weakly convex. -/
theorem isWeakConvexEReal_fSep {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (ρ : ℝ) :
    IsWeakConvexEReal ρ (fSep n τ ρ) := by
  rw [fSep_def, isWeakConvexEReal_coe_iff]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, (τ * |y i| - (ρ / 2) * y i ^ 2)) + ρ / 2 * ‖y‖ ^ 2) =
      fun y ↦ ∑ i : Fin n, τ * |y i| := by
    ext y; rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  nlinarith

/-- The effective domain `{y | fSep n τ ρ y ≠ ⊤}` equals `Set.univ` and has nonempty interior. -/
theorem interior_dom_fSep_nonempty (n : ℕ) (τ ρ : ℝ) :
    (interior {y : EuclideanSpace ℝ (Fin n) | fSep n τ ρ y ≠ ⊤}).Nonempty := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | fSep n τ ρ y ≠ ⊤} = Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, ne_eq, fSep_apply, EReal.coe_ne_top,
      not_false_eq_true, Set.mem_univ]
  rw [heq, interior_univ]; exact ⟨0, Set.mem_univ 0⟩

/-- Genuine nonconvexity witness: for `1 ≤ n`, `0 ≤ τ`, and `0 < ρ`, `fSep n τ ρ` is not convex
(`¬ IsWeakConvexEReal 0 (fSep n τ ρ)`). -/
theorem not_isWeakConvexEReal_zero_fSep {n : ℕ} (hn : 1 ≤ n) {τ ρ : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    ¬ IsWeakConvexEReal 0 (fSep n τ ρ) := by
  rw [fSep_def, isWeakConvexEReal_coe_iff]
  intro hconv
  set t : ℝ := 2 * τ / ρ + 1
  have ht : 0 < t := by positivity
  set i₀ : Fin n := ⟨0, hn⟩
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if i = i₀ then t else 0)
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module] at hmid
  simp only [zero_div, zero_mul, add_zero, smul_eq_mul, PiLp.zero_apply, abs_zero, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, Finset.sum_const_zero]
    at hmid
  have hx_sum : ∑ i : Fin n, (τ * |x i| - (ρ / 2) * x i ^ 2) = τ * t - (ρ / 2) * t ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp [x, abs_of_pos ht]
    · intro i _ hi; simp [x, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hnegx_sum : ∑ i : Fin n, (τ * |(-x) i| - (ρ / 2) * (-x) i ^ 2) =
      ∑ i : Fin n, (τ * |x i| - (ρ / 2) * x i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hnegx_sum, hx_sum] at hmid
  have hneg_val : τ * t - (ρ / 2) * t ^ 2 < 0 := by
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    have hsub : τ - (ρ / 2) * t < 0 := by
      calc τ - (ρ / 2) * t = -(ρ / 2) := by dsimp [t]; field_simp [hρ_ne]; ring
        _ < 0 := by linarith
    nlinarith [mul_neg_of_pos_of_neg ht hsub]
  linarith

end WeaklyConvexSeparableWitness

end Papers.arxiv_2607_08670
