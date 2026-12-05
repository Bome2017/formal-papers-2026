module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Polynomial Transition Steps and Smooth Compactly Supported Mollifiers

This module constructs the two baseline transition and mollification gadgets used in the
one-dimensional higher-order Hölder stationary-point lower bounds (`arXiv:2610.16295v1`,
`arxiv.tex`):

1. **Polynomial transition step `etaP p`**: defined on `[0, 1]` by the normalized incomplete Beta
   integral `betaPoly p t = (∫ u in 0..t, u ^ p * (1 - u) ^ p) / ∫ u in 0..1, u ^ p * (1 - u) ^ p`
   and extended by `0` on `(-∞, 0]` and `1` on `[1, ∞)`. It belongs to `C^p(ℝ)`, satisfies
   `0 ≤ etaP p t ≤ 1`, has vanishing derivatives of orders `1 ≤ r ≤ p` at `0` and `1`, and has
   globally bounded, globally Lipschitz derivatives of orders `1 ≤ r ≤ p`.
2. **Smooth compactly supported mollifier `mollifierPhi` and smooth step `smoothStepPhi`**:
   constructed from a normalized `ContDiffBump` kernel supported in `(-1 / 2, 1 / 2)` with unit
   integral. Both `mollifierPhi` and its antiderivative step `smoothStepPhi` are `C^∞(ℝ)`
   (`ContDiff ℝ ∞`), with `smoothStepPhi` equal to `0` on `(-∞, 0]` and `1` on `[1, ∞)`, and
   uniformly bounded derivatives of all finite orders.

## Main declarations

* `betaPolyIntegrand`, `betaPolyNormConst`,
  `betaPolyNormConst_pos`, `betaPoly`:
  normalized Beta polynomial transition on `[0, 1]`.
* `betaPoly_zero`, `betaPoly_one`,
  `betaPoly_nonneg_of_mem_Icc`,
  `betaPoly_le_one_of_mem_Icc`,
  `contDiff_betaPoly`,
  `iteratedDeriv_betaPoly_zero`,
  `iteratedDeriv_betaPoly_one`.
* `etaP`, `etaP_of_nonpos`,
  `etaP_of_one_le`, `etaP_of_mem_Icc`,
  `etaP_nonneg`, `etaP_le_one`,
  `etaP_zero`, `etaP_one`,
  `contDiff_etaP`, `iteratedDeriv_etaP_of_neg`,
  `iteratedDeriv_etaP_of_gt_one`,
  `iteratedDeriv_etaP_zero`,
  `iteratedDeriv_etaP_one`,
  `exists_etaP_deriv_bound`.
* `bumpKernel`, `mollifierPhi`,
  `mollifierPhi_nonneg`, `contDiff_mollifierPhi`,
  `hasCompactSupport_mollifierPhi`,
  `mollifierPhi_eq_zero_of_abs_ge_half`,
  `integral_mollifierPhi`,
  `integral_mollifierPhi_Icc`,
  `exists_mollifierPhi_L1_bound`.
* `smoothStepPhi`, `hasDerivAt_smoothStepPhi`,
  `contDiff_smoothStepPhi`,
  `smoothStepPhi_of_nonpos`,
  `smoothStepPhi_of_one_le`, `smoothStepPhi_nonneg`,
  `smoothStepPhi_le_one`,
  `iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo`,
  `exists_smoothStepPhi_deriv_bound`.

## Source correspondence

* `arxiv.tex` (`arXiv:2610.16295v1`):
  - Construction of the `C^p` polynomial transition `η_p` (lines 741–750).
  - Compactly supported smooth mollifier `φ ∈ C_c^∞(ℝ)` (lines 1064–1074).
  - Smooth step function `Φ ∈ C^∞(ℝ)` (lines 1535–1539).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2610_16295

/-! ### Part A: Polynomial step function `etaP` -/

/-- Unnormalized Beta integrand `u ^ p * (1 - u) ^ p` on `ℝ`. -/
def betaPolyIntegrand (p : ℕ) (u : ℝ) : ℝ :=
  u ^ p * (1 - u) ^ p

/-- Unfolding identity for `betaPolyIntegrand`. -/
theorem betaPolyIntegrand_def (p : ℕ) (u : ℝ) :
    betaPolyIntegrand p u = u ^ p * (1 - u) ^ p :=
  rfl

private lemma betaPolyIntegrand_nonneg {p : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ betaPolyIntegrand p u :=
  mul_nonneg (pow_nonneg hu.1 p) (pow_nonneg (sub_nonneg.mpr hu.2) p)

private lemma continuous_betaPolyIntegrand (p : ℕ) : Continuous (betaPolyIntegrand p) := by
  unfold betaPolyIntegrand
  fun_prop

private lemma betaPolyIntegrand_one_sub (p : ℕ) (u : ℝ) :
    betaPolyIntegrand p (1 - u) = betaPolyIntegrand p u := by
  simp only [betaPolyIntegrand, sub_sub_cancel, mul_comm]

private lemma betaPolyIntegrand_eq_sum (p : ℕ) (u : ℝ) :
    betaPolyIntegrand p u =
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℝ) * (-1 : ℝ) ^ k * u ^ (p + k) := by
  rw [betaPolyIntegrand, sub_eq_neg_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, neg_pow, pow_add]
  ring

private lemma intervalIntegral_betaPolyIntegrand (p : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, betaPolyIntegrand p u =
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (-1 : ℝ) ^ k * (t ^ (p + k + 1) / ((p + k : ℕ) + 1)) := by
  have hfun : betaPolyIntegrand p = fun u ↦
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℝ) * (-1 : ℝ) ^ k * u ^ (p + k) :=
    funext (betaPolyIntegrand_eq_sum p)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [Nat.cast_add]
  · intro k _
    exact (continuous_const.mul (continuous_pow (p + k))).intervalIntegrable 0 t

/-- Normalization constant `∫ u in 0..1, u ^ p * (1 - u) ^ p` for `betaPoly p`. -/
def betaPolyNormConst (p : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, betaPolyIntegrand p u

/-- Unfolding identity for `betaPolyNormConst`. -/
theorem betaPolyNormConst_def (p : ℕ) :
    betaPolyNormConst p = ∫ u in (0 : ℝ)..1, betaPolyIntegrand p u :=
  rfl

/-- The normalization constant `betaPolyNormConst p` is strictly positive for all `p`. -/
theorem betaPolyNormConst_pos (p : ℕ) : 0 < betaPolyNormConst p := by
  rw [betaPolyNormConst_def]
  refine intervalIntegral.integral_pos zero_lt_one (continuous_betaPolyIntegrand p).continuousOn
    (fun u hu ↦ betaPolyIntegrand_nonneg ⟨hu.1.le, hu.2⟩) ⟨1 / 2, by norm_num, ?_⟩
  simp only [betaPolyIntegrand]
  norm_num

/-- Normalized incomplete Beta polynomial on `ℝ`, increasing from `0` to `1` on `[0, 1]`. -/
def betaPoly (p : ℕ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..t, betaPolyIntegrand p u) / betaPolyNormConst p

/-- Unfolding identity for `betaPoly`. -/
theorem betaPoly_def (p : ℕ) (t : ℝ) :
    betaPoly p t = (∫ u in (0 : ℝ)..t, betaPolyIntegrand p u) / betaPolyNormConst p :=
  rfl

/-- At `0`, `betaPoly p` vanishes. -/
@[simp]
theorem betaPoly_zero (p : ℕ) : betaPoly p 0 = 0 := by
  simp [betaPoly_def]

/-- At `1`, `betaPoly p` equals `1`. -/
@[simp]
theorem betaPoly_one (p : ℕ) : betaPoly p 1 = 1 := by
  rw [betaPoly_def, ← betaPolyNormConst_def, div_self (betaPolyNormConst_pos p).ne']

/-- On `[0, 1]`, `betaPoly p` is nonnegative. -/
theorem betaPoly_nonneg_of_mem_Icc {p : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ betaPoly p t := by
  rw [betaPoly_def]
  refine div_nonneg ?_ (betaPolyNormConst_pos p).le
  exact intervalIntegral.integral_nonneg ht.1 fun u hu ↦
    betaPolyIntegrand_nonneg ⟨hu.1, hu.2.trans ht.2⟩

/-- On `[0, 1]`, `betaPoly p` is bounded above by `1`. -/
theorem betaPoly_le_one_of_mem_Icc {p : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    betaPoly p t ≤ 1 := by
  rw [betaPoly_def, div_le_one (betaPolyNormConst_pos p), betaPolyNormConst_def]
  have hcont := continuous_betaPolyIntegrand p
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 t)
    (hcont.intervalIntegrable (μ := volume) t 1)]
  refine le_add_of_nonneg_right ?_
  exact intervalIntegral.integral_nonneg ht.2 fun u hu ↦
    betaPolyIntegrand_nonneg ⟨ht.1.trans hu.1, hu.2⟩

/-- `betaPoly p` is globally real-analytic (and in particular `C^∞`). -/
theorem contDiff_betaPoly (p : ℕ) : ContDiff ℝ ⊤ (betaPoly p) := by
  have heq : betaPoly p = fun t ↦
      (∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (-1 : ℝ) ^ k * (t ^ (p + k + 1) / ((p + k : ℕ) + 1))) /
        betaPolyNormConst p := by
    ext t
    rw [betaPoly_def, intervalIntegral_betaPolyIntegrand]
  rw [heq]
  refine ContDiff.div_const (ContDiff.sum fun k _ ↦ ?_) _
  exact contDiff_const.mul ((contDiff_id.pow _).div_const _)

private lemma hasDerivAt_betaPoly (p : ℕ) (t : ℝ) :
    HasDerivAt (betaPoly p) (betaPolyIntegrand p t / betaPolyNormConst p) t := by
  have hcont := continuous_betaPolyIntegrand p
  have hint := intervalIntegral.integral_hasDerivAt_right
    (a := (0 : ℝ)) (b := t) (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  change HasDerivAt
    (fun x ↦ (∫ u in (0 : ℝ)..x, betaPolyIntegrand p u) / betaPolyNormConst p)
    (betaPolyIntegrand p t / betaPolyNormConst p) t
  exact hint.div_const (betaPolyNormConst p)

private lemma deriv_betaPoly (p : ℕ) :
    deriv (betaPoly p) = fun t ↦ betaPolyIntegrand p t / betaPolyNormConst p :=
  funext fun t ↦ (hasDerivAt_betaPoly p t).deriv

private lemma iteratedDeriv_betaPolyIntegrand_zero {p k : ℕ} (hk : k < p) :
    iteratedDeriv k (betaPolyIntegrand p) 0 = 0 := by
  have hfun : betaPolyIntegrand p = (fun u : ℝ ↦ u ^ p) * (fun u : ℝ ↦ (1 - u) ^ p) := rfl
  rw [hfun, iteratedDeriv_mul ((contDiff_id.pow p).contDiffAt)
    (((contDiff_const.sub contDiff_id).pow p).contDiffAt)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hip : i ≠ p := by
    have := Finset.mem_range.mp hi
    omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right hip]
  simp

private lemma iteratedDeriv_betaPolyIntegrand_one {p k : ℕ} (hk : k < p) :
    iteratedDeriv k (betaPolyIntegrand p) 1 = 0 := by
  have hsym : (fun z : ℝ ↦ betaPolyIntegrand p (1 - z)) = betaPolyIntegrand p :=
    funext (betaPolyIntegrand_one_sub p)
  have h0 := iteratedDeriv_betaPolyIntegrand_zero hk
  rw [← hsym] at h0
  have hcomp := congrFun (iteratedDeriv_comp_const_sub k (betaPolyIntegrand p) 1) 0
  rw [hcomp, smul_eq_mul, sub_zero, mul_eq_zero] at h0
  rcases h0 with hpow | hres
  · exact absurd hpow (pow_ne_zero k (by norm_num))
  · exact hres

/-- Derivatives of `betaPoly p` of orders `1 ≤ r ≤ p` vanish at `0`. -/
theorem iteratedDeriv_betaPoly_zero {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    iteratedDeriv r (betaPoly p) 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', deriv_betaPoly, iteratedDeriv_div_const,
    iteratedDeriv_betaPolyIntegrand_zero (by omega), zero_div]

/-- Derivatives of `betaPoly p` of orders `1 ≤ r ≤ p` vanish at `1`. -/
theorem iteratedDeriv_betaPoly_one {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    iteratedDeriv r (betaPoly p) 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', deriv_betaPoly, iteratedDeriv_div_const,
    iteratedDeriv_betaPolyIntegrand_one (by omega), zero_div]

/-- Piecewise polynomial `C^p` step function equal to `0` on `(-∞, 0]`, `betaPoly p` on
`[0, 1]`, and `1` on `[1, ∞)`. -/
def etaP (p : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else betaPoly p t

/-- Unfolding identity for `etaP`. -/
theorem etaP_def (p : ℕ) (t : ℝ) :
    etaP p t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else betaPoly p t :=
  rfl

/-- `etaP p` vanishes on `(-∞, 0]`. -/
theorem etaP_of_nonpos {p : ℕ} {t : ℝ} (ht : t ≤ 0) : etaP p t = 0 := by
  simp [etaP_def, ht]

/-- `etaP p` equals `1` on `[1, ∞)`. -/
theorem etaP_of_one_le {p : ℕ} {t : ℝ} (ht : 1 ≤ t) : etaP p t = 1 := by
  have ht0 : ¬ t ≤ 0 := by linarith
  simp [etaP_def, ht0, ht]

/-- On `[0, 1]`, `etaP p` agrees with `betaPoly p`. -/
theorem etaP_of_mem_Icc {p : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : etaP p t = betaPoly p t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [etaP_of_nonpos le_rfl]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [etaP_of_one_le le_rfl]
  simp [etaP_def, ht0.not_ge, ht1.not_ge]

/-- `etaP p` is everywhere nonnegative. -/
theorem etaP_nonneg (p : ℕ) (t : ℝ) : 0 ≤ etaP p t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [etaP_of_nonpos ht0]
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [etaP_of_one_le ht1]; exact zero_le_one
  rw [etaP_of_mem_Icc ⟨ht0.le, ht1.le⟩]
  exact betaPoly_nonneg_of_mem_Icc ⟨ht0.le, ht1.le⟩

/-- `etaP p` is bounded above by `1`. -/
theorem etaP_le_one (p : ℕ) (t : ℝ) : etaP p t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [etaP_of_nonpos ht0]; exact zero_le_one
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [etaP_of_one_le ht1]
  rw [etaP_of_mem_Icc ⟨ht0.le, ht1.le⟩]
  exact betaPoly_le_one_of_mem_Icc ⟨ht0.le, ht1.le⟩

/-- At `0`, `etaP p` equals `0`. -/
@[simp]
theorem etaP_zero (p : ℕ) : etaP p 0 = 0 :=
  etaP_of_nonpos le_rfl

/-- At `1`, `etaP p` equals `1`. -/
@[simp]
theorem etaP_one (p : ℕ) : etaP p 1 = 1 :=
  etaP_of_one_le le_rfl

/-- `etaP p` is `p`-times continuously differentiable on `ℝ`. -/
theorem contDiff_etaP (p : ℕ) : ContDiff ℝ p (etaP p) := by
  let rightPiece : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else betaPoly p (u + 1)
  have hbeta : ContDiff ℝ p (betaPoly p) := (contDiff_betaPoly p).of_le le_top
  have hright0 : ContDiff ℝ p rightPiece := by
    refine ContDiff.if_nonneg contDiff_const (hbeta.comp (contDiff_id.add contDiff_const)) ?_
    intro i hi
    rcases i with _ | k
    · simp [betaPoly_one]
    · simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [congrFun (iteratedDeriv_comp_add_const (k + 1) (betaPoly p) 1) 0, zero_add,
        iteratedDeriv_betaPoly_one (by omega) hi]
  let upper : ℝ → ℝ := fun t ↦ rightPiece (t - 1)
  have hupper : ContDiff ℝ p upper := hright0.comp (contDiff_id.sub contDiff_const)
  have hupper_eq : ∀ t < 1, upper t = betaPoly p t := fun t ht ↦ by
    simp [upper, rightPiece, ht.not_ge]
  have hev0 : upper =ᶠ[𝓝 0] betaPoly p := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    exact hupper_eq t ht
  have hglue : ContDiff ℝ p (fun t ↦ if 0 ≤ t then upper t else 0) := by
    refine ContDiff.if_nonneg hupper contDiff_const ?_
    intro i hi
    rw [hev0.iteratedDeriv_eq i]
    rcases i with _ | k
    · simp [betaPoly_zero]
    · simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact iteratedDeriv_betaPoly_zero (by omega) hi
  have heq : (fun t ↦ if 0 ≤ t then upper t else 0) = etaP p := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [etaP_of_nonpos ht.le, ht.not_ge]
    · simp [etaP_zero, hupper_eq 0 zero_lt_one, betaPoly_zero]
    · have ht0 : ¬ t ≤ 0 := ht.not_ge
      by_cases ht1 : 1 ≤ t
      · have h0t1 : 0 ≤ t - 1 := sub_nonneg.mpr ht1
        simp only [ht.le, ↓reduceIte, upper, rightPiece, h0t1, etaP_of_one_le ht1]
      · have h0t1 : ¬ 0 ≤ t - 1 := by linarith
        simp only [ht.le, ↓reduceIte, upper, rightPiece, h0t1, etaP_def, ht0, ht1,
          sub_add_cancel]
  rwa [← heq]

/-- On `(-∞, 0)`, every iterated derivative of `etaP p` vanishes. -/
theorem iteratedDeriv_etaP_of_neg {p r : ℕ} {t : ℝ} (ht : t < 0) :
    iteratedDeriv r (etaP p) t = 0 := by
  have hev : etaP p =ᶠ[𝓝 t] 0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact etaP_of_nonpos hx.le
  simpa using hev.iteratedDeriv_eq r

/-- On `(1, ∞)`, every iterated derivative of `etaP p` of order `r ≥ 1` vanishes. -/
theorem iteratedDeriv_etaP_of_gt_one {p r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 1 < t) :
    iteratedDeriv r (etaP p) t = 0 := by
  have hev : etaP p =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact etaP_of_one_le hx.le
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_const, ite_eq_right (by omega)]

private lemma continuous_eq_zero_at_of_nhdsWithin {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    [NeBot (𝓝[s] a)] (hf : Continuous f) (hfs : ∀ x ∈ s, f x = 0) : f a = 0 :=
  tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun x hx ↦ (hfs x hx).symm)

/-- At `0`, every iterated derivative of `etaP p` of order `1 ≤ r ≤ p` vanishes. -/
theorem iteratedDeriv_etaP_zero {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    iteratedDeriv r (etaP p) 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact continuous_eq_zero_at_of_nhdsWithin (s := Iio 0)
    ((contDiff_etaP p).continuous_iteratedDeriv (k + 1) (by exact_mod_cast hrp))
    fun t ht ↦ iteratedDeriv_etaP_of_neg ht

/-- At `1`, every iterated derivative of `etaP p` of order `1 ≤ r ≤ p` vanishes. -/
theorem iteratedDeriv_etaP_one {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    iteratedDeriv r (etaP p) 1 = 0 :=
  continuous_eq_zero_at_of_nhdsWithin (s := Ioi 1)
    ((contDiff_etaP p).continuous_iteratedDeriv r (by exact_mod_cast hrp))
    fun t ht ↦ iteratedDeriv_etaP_of_gt_one hr1 ht

private lemma iteratedDeriv_etaP_eq_betaPoly_of_mem_Icc {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv r (etaP p) t = iteratedDeriv r (betaPoly p) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [iteratedDeriv_etaP_zero hr1 hrp, iteratedDeriv_betaPoly_zero hr1 hrp]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [iteratedDeriv_etaP_one hr1 hrp, iteratedDeriv_betaPoly_one hr1 hrp]
  have hev : etaP p =ᶠ[𝓝 t] betaPoly p := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
    exact etaP_of_mem_Icc ⟨hx.1.le, hx.2.le⟩
  exact hev.iteratedDeriv_eq r

private lemma iteratedDeriv_etaP_eq_projIcc {p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) (t : ℝ) :
    iteratedDeriv r (etaP p) t =
      iteratedDeriv r (betaPoly p) (projIcc (0 : ℝ) 1 zero_le_one t) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [projIcc_of_le_left zero_le_one ht0, Subtype.coe_mk, iteratedDeriv_betaPoly_zero hr1 hrp]
    rcases lt_or_eq_of_le ht0 with hlt | rfl
    · exact iteratedDeriv_etaP_of_neg hlt
    · exact iteratedDeriv_etaP_zero hr1 hrp
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [projIcc_of_right_le zero_le_one ht1, Subtype.coe_mk, iteratedDeriv_betaPoly_one hr1 hrp]
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · exact iteratedDeriv_etaP_of_gt_one hr1 hlt
    · exact iteratedDeriv_etaP_one hr1 hrp
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  rw [projIcc_of_mem zero_le_one htIcc, Subtype.coe_mk]
  exact iteratedDeriv_etaP_eq_betaPoly_of_mem_Icc hr1 hrp htIcc

private lemma abs_projIcc_sub_le (x y : ℝ) :
    |(projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - (projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp [ha, hb] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [ha, hb] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
  simp only [coe_projIcc]
  exact (hmax _ _).trans (hmin x y)

/-- For every `p`, there exists `K ≥ 2` such that all derivatives `iteratedDeriv r (etaP p)` of
orders `1 ≤ r ≤ p` are globally bounded by `K / 2` and globally `(K / 2)`-Lipschitz on `ℝ`. -/
theorem exists_etaP_deriv_bound (p : ℕ) :
    ∃ K : ℝ, 2 ≤ K ∧
      (∀ r, 1 ≤ r → r ≤ p → ∀ t, |iteratedDeriv r (etaP p) t| ≤ K / 2) ∧
      (∀ r, 1 ≤ r → r ≤ p → ∀ x y : ℝ,
        |iteratedDeriv r (etaP p) x - iteratedDeriv r (etaP p) y| ≤ (K / 2) * |x - y|) := by
  let g : ℝ → ℝ := fun t ↦ ∑ r ∈ Finset.range (p + 2), |iteratedDeriv r (betaPoly p) t|
  have hgcont : Continuous g := continuous_finsetSum _ fun r _ ↦
    ((contDiff_betaPoly p).continuous_iteratedDeriv r le_top).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hgcont.continuousOn
  have hMbound : ∀ r ≤ p + 1, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv r (betaPoly p) t| ≤ M := by
    intro r hr t ht
    have hg0 : 0 ≤ g t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc |iteratedDeriv r (betaPoly p) t|
        ≤ g t := Finset.single_le_sum (f := fun j ↦ |iteratedDeriv j (betaPoly p) t|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hr)
      _ = ‖g t‖ := (Real.norm_of_nonneg hg0).symm
      _ ≤ M := hM t ht
  refine ⟨2 * max 1 M, by linarith [le_max_left 1 M], ?_, ?_⟩
  · intro r hr1 hrp t
    have hK2 : max 1 M = (2 * max 1 M) / 2 := by ring
    rw [← hK2]
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [iteratedDeriv_etaP_of_neg ht0, abs_zero]
      exact le_trans zero_le_one (le_max_left 1 M)
    rcases lt_or_ge 1 t with ht1 | ht1
    · rw [iteratedDeriv_etaP_of_gt_one hr1 ht1, abs_zero]
      exact le_trans zero_le_one (le_max_left 1 M)
    rw [iteratedDeriv_etaP_eq_betaPoly_of_mem_Icc hr1 hrp ⟨ht0, ht1⟩]
    exact (hMbound r (by omega) t ⟨ht0, ht1⟩).trans (le_max_right 1 M)
  · intro r hr1 hrp x y
    have hK2 : max 1 M = (2 * max 1 M) / 2 := by ring
    rw [← hK2, iteratedDeriv_etaP_eq_projIcc hr1 hrp x, iteratedDeriv_etaP_eq_projIcc hr1 hrp y]
    have hdiff : ∀ z ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (iteratedDeriv r (betaPoly p)) z := fun z _ ↦
      ((contDiff_betaPoly p).differentiable_iteratedDeriv r (by simp)).differentiableAt
    have hderiv_le : ∀ z ∈ Icc (0 : ℝ) 1,
        ‖deriv (iteratedDeriv r (betaPoly p)) z‖ ≤ max 1 M := fun z hz ↦ by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact (hMbound (r + 1) (by omega) z hz).trans (le_max_right 1 M)
    have hlip := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hderiv_le
      (projIcc (0 : ℝ) 1 zero_le_one y).2 (projIcc (0 : ℝ) 1 zero_le_one x).2
    simp only [Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (abs_projIcc_sub_le x y)
      (le_trans zero_le_one (le_max_left 1 M)))

/-! ### Part B: Smooth compactly supported mollifier `mollifierPhi` and step `smoothStepPhi` -/

/-- Fixed `C^∞` bump function centered at `0` with inner radius `1 / 4` and outer radius
`1 / 2`. -/
def bumpKernel : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Normalized `C_c^∞(ℝ)` mollifier kernel supported in `(-1 / 2, 1 / 2)` with unit Lebesgue
integral. -/
def mollifierPhi : ℝ → ℝ :=
  bumpKernel.normed volume

/-- Unfolding identity for `mollifierPhi`. -/
theorem mollifierPhi_def (t : ℝ) : mollifierPhi t = bumpKernel.normed volume t :=
  rfl

/-- `mollifierPhi` is everywhere nonnegative. -/
theorem mollifierPhi_nonneg (t : ℝ) : 0 ≤ mollifierPhi t :=
  bumpKernel.nonneg_normed t

/-- `mollifierPhi` is infinitely differentiable (`C^∞`). -/
theorem contDiff_mollifierPhi : ContDiff ℝ ∞ mollifierPhi :=
  bumpKernel.contDiff_normed

/-- `mollifierPhi` has compact support. -/
theorem hasCompactSupport_mollifierPhi : HasCompactSupport mollifierPhi :=
  bumpKernel.hasCompactSupport_normed

/-- `mollifierPhi` vanishes outside `(-1 / 2, 1 / 2)`. -/
theorem mollifierPhi_eq_zero_of_abs_ge_half {t : ℝ} (ht : 1 / 2 ≤ |t|) : mollifierPhi t = 0 := by
  rw [← Function.notMem_support, mollifierPhi, bumpKernel.support_normed_eq,
    Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
  simpa [bumpKernel] using ht

/-- The total Lebesgue integral of `mollifierPhi` on `ℝ` equals `1`. -/
theorem integral_mollifierPhi : ∫ t, mollifierPhi t = 1 :=
  bumpKernel.integral_normed

/-- The interval integral of `mollifierPhi` over `[-1 / 2, 1 / 2]` equals `1`. -/
theorem integral_mollifierPhi_Icc : ∫ t in (-1 / 2 : ℝ)..(1 / 2), mollifierPhi t = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mollifierPhi
  · intro t ht
    refine mollifierPhi_eq_zero_of_abs_ge_half ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · exact (by linarith : 1 / 2 ≤ -t).trans (neg_le_abs t)
    · exact ht.le.trans (le_abs_self t)

/-- For every `p`, the `L¹` norms of derivatives of `mollifierPhi` of orders `k ≤ p` are uniformly
bounded by a constant `M ≥ 1`. -/
theorem exists_mollifierPhi_L1_bound (p : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k ≤ p, (∫ t, |iteratedDeriv k mollifierPhi t|) ≤ M := by
  refine ⟨max 1 (∑ k ∈ Finset.range (p + 1), ∫ t, |iteratedDeriv k mollifierPhi t|),
    le_max_left _ _, fun k hk ↦ ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  refine Finset.single_le_sum (f := fun j ↦ ∫ t, |iteratedDeriv j mollifierPhi t|)
    (fun j _ ↦ MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) ?_
  exact Finset.mem_range_succ_iff.mpr hk

/-- Smooth `C^∞` step function obtained by integrating `mollifierPhi` from `-1 / 2` to
`t - 1 / 2`. -/
def smoothStepPhi (t : ℝ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(t - 1 / 2), mollifierPhi u

/-- Unfolding identity for `smoothStepPhi`. -/
theorem smoothStepPhi_def (t : ℝ) :
    smoothStepPhi t = ∫ u in (-1 / 2 : ℝ)..(t - 1 / 2), mollifierPhi u :=
  rfl

/-- `smoothStepPhi` has derivative `mollifierPhi (t - 1 / 2)` at every `t : ℝ`. -/
theorem hasDerivAt_smoothStepPhi (t : ℝ) :
    HasDerivAt smoothStepPhi (mollifierPhi (t - 1 / 2)) t := by
  have hcont : Continuous mollifierPhi := contDiff_mollifierPhi.continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (a := (-1 / 2 : ℝ)) (b := t - 1 / 2)
    (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hsub : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
  change HasDerivAt (fun x ↦ ∫ u in (-1 / 2 : ℝ)..(x - 1 / 2), mollifierPhi u)
    (mollifierPhi (t - 1 / 2)) t
  simpa only [Function.comp_def, mul_one] using hint.comp t hsub

private lemma deriv_smoothStepPhi :
    deriv smoothStepPhi = fun t ↦ mollifierPhi (t - 1 / 2) :=
  funext fun t ↦ (hasDerivAt_smoothStepPhi t).deriv

/-- `smoothStepPhi` is infinitely differentiable (`C^∞`). -/
theorem contDiff_smoothStepPhi : ContDiff ℝ ∞ smoothStepPhi := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothStepPhi t).differentiableAt, ?_⟩
  rw [deriv_smoothStepPhi]
  exact contDiff_mollifierPhi.comp (contDiff_id.sub contDiff_const)

/-- `smoothStepPhi` vanishes on `(-∞, 0]`. -/
theorem smoothStepPhi_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothStepPhi t = 0 := by
  rw [smoothStepPhi_def, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (by linarith)]
  rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
  · simp
  · intro u hu
    refine mollifierPhi_eq_zero_of_abs_ge_half ?_
    have hu_le : u ≤ -1 / 2 := hu.2
    linarith [neg_le_abs u]

/-- `smoothStepPhi` equals `1` on `[1, ∞)`. -/
theorem smoothStepPhi_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothStepPhi t = 1 := by
  have hcont := contDiff_mollifierPhi.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2 : ℝ) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (t - 1 / 2))
  rw [smoothStepPhi_def, ← hsplit, integral_mollifierPhi_Icc]
  have htail : ∫ u in (1 / 2 : ℝ)..(t - 1 / 2), mollifierPhi u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact mollifierPhi_eq_zero_of_abs_ge_half (hu.1.le.trans (le_abs_self u))
  linarith

/-- At `0`, `smoothStepPhi` equals `0`. -/
@[simp]
theorem smoothStepPhi_zero : smoothStepPhi 0 = 0 :=
  smoothStepPhi_of_nonpos le_rfl

/-- At `1`, `smoothStepPhi` equals `1`. -/
@[simp]
theorem smoothStepPhi_one : smoothStepPhi 1 = 1 :=
  smoothStepPhi_of_one_le le_rfl

/-- `smoothStepPhi` is everywhere nonnegative. -/
theorem smoothStepPhi_nonneg (t : ℝ) : 0 ≤ smoothStepPhi t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothStepPhi_of_nonpos ht]
  rw [smoothStepPhi_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ mollifierPhi_nonneg u

/-- `smoothStepPhi` is everywhere bounded above by `1`. -/
theorem smoothStepPhi_le_one (t : ℝ) : smoothStepPhi t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [smoothStepPhi_of_nonpos ht0]; exact zero_le_one
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [smoothStepPhi_of_one_le ht1]
  have hcont := contDiff_mollifierPhi.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2 : ℝ) (t - 1 / 2))
    (hcont.intervalIntegrable (μ := volume) (t - 1 / 2) (1 / 2))
  have htail : 0 ≤ ∫ u in (t - 1 / 2)..(1 / 2 : ℝ), mollifierPhi u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ mollifierPhi_nonneg u
  linarith [integral_mollifierPhi_Icc, smoothStepPhi_def t]

/-- Every positive-order derivative of `smoothStepPhi` vanishes outside `(0, 1)`. -/
theorem iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : t ∉ Ioo (0 : ℝ) 1) : iteratedDeriv q smoothStepPhi t = 0 := by
  have hcont : Continuous (iteratedDeriv q smoothStepPhi) :=
    contDiff_smoothStepPhi.continuous_iteratedDeriv q (WithTop.coe_le_coe.mpr le_top)
  have hneg : ∀ x < 0, iteratedDeriv q smoothStepPhi x = 0 := fun x hx ↦ by
    have hev : smoothStepPhi =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact smoothStepPhi_of_nonpos hy.le
    simpa using hev.iteratedDeriv_eq q
  have hpos : ∀ x : ℝ, 1 < x → iteratedDeriv q smoothStepPhi x = 0 := fun x hx ↦ by
    have hev : smoothStepPhi =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact smoothStepPhi_of_one_le hy.le
    rw [hev.iteratedDeriv_eq q, iteratedDeriv_const, ite_eq_right (by omega)]
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hneg t hlt
    · exact continuous_eq_zero_at_of_nhdsWithin (s := Iio 0) hcont hneg
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hpos t hlt
    · exact continuous_eq_zero_at_of_nhdsWithin (s := Ioi 1) hcont hpos

/-- For every `p`, there exists `B ≥ 1` bounding `|iteratedDeriv q smoothStepPhi t|` uniformly
over all `t : ℝ` and all orders `1 ≤ q ≤ p + 1`. -/
theorem exists_smoothStepPhi_deriv_bound (p : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q, 1 ≤ q → q ≤ p + 1 → ∀ t, |iteratedDeriv q smoothStepPhi t| ≤ B := by
  let g : ℝ → ℝ := fun t ↦ ∑ q ∈ Finset.range (p + 2), |iteratedDeriv q smoothStepPhi t|
  have hgcont : Continuous g := continuous_finsetSum _ fun q _ ↦
    (contDiff_smoothStepPhi.continuous_iteratedDeriv q (WithTop.coe_le_coe.mpr le_top)).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hgcont.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun q hq1 hqp t ↦ ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have hg0 : 0 ≤ g t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_trans ?_ (le_max_right 1 M)
    calc |iteratedDeriv q smoothStepPhi t|
        ≤ g t := Finset.single_le_sum (f := fun j ↦ |iteratedDeriv j smoothStepPhi t|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hqp)
      _ = ‖g t‖ := (Real.norm_of_nonneg hg0).symm
      _ ≤ M := hM t ⟨ht.1.le, ht.2.le⟩
  · rw [iteratedDeriv_smoothStepPhi_eq_zero_of_not_mem_Ioo hq1 ht, abs_zero]
    exact le_trans zero_le_one (le_max_left 1 M)

end Papers.arxiv_2610_16295
