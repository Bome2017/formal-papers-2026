module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The Auxiliary Function `Γ`, Its Half-Angle Form `G`, and the Constant `κ`

This module formalizes the core special-function definitions and analytic identities from Stanley
Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`):

* `gamma` (`Γ`): the odd real function
  `Γ(t) = 1 / t - ((1 - t ^ 2) / t ^ 2) * artanh t` for `t ∈ (-1, 1) \ {0}`, continuously
  extended by `Γ(0) = 0` and `Γ(±1) = ±1`.
* `halfAngleGamma` (`G`): the half-angle cotangent representation
  `G(x) = (x ^ 4 - 1 - 4 * x ^ 2 * log x) / (x ^ 2 - 1) ^ 2` for `x ≠ 1` with `G(1) = 0`,
  satisfying `Γ(cos θ) = G(cot(θ / 2))` for `0 < θ < π`.
* `gamma_half` and `kappa`: the equilateral evaluation `Γ(1 / 2) = 2 - (3 / 2) * log 3` and the
  sharp inequality constant `κ = 10 - 9 * log 3` together with the two-sided bounds `0 < κ < 1 / 8`.
* `hasSum_gamma`, `contDiffOn_gamma_Ioo`, and `continuousOn_gamma_Icc`: the odd power series
  expansion of `Γ(t)` on `(-1, 1)`, infinite differentiability on `(-1, 1)`, and continuity on
  `[-1, 1]`.
* `hasDerivAt_gamma` and `iteratedDeriv_gamma_one` through `iteratedDeriv_gamma_four`: explicit
  closed forms for the first four derivatives of `Γ` on `(-1, 1) \ {0}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_27491

open Filter Set
open scoped Topology

/-! ### Definition and Basic Algebraic Properties of `Γ` -/

/-- The auxiliary function `Γ(t) = 1 / t - ((1 - t ^ 2) / t ^ 2) * artanh t`, extended
continuously by `Γ(0) = 0`, `Γ(1) = 1`, and `Γ(-1) = -1`. -/
noncomputable def gamma (t : ℝ) : ℝ :=
  if t = 0 then 0
  else if t = 1 then 1
  else if t = -1 then -1
  else 1 / t - (1 - t ^ 2) / t ^ 2 * Real.artanh t

/-- Definitional unfolding of `gamma`. -/
theorem gamma_def (t : ℝ) :
    gamma t =
      if t = 0 then 0
      else if t = 1 then 1
      else if t = -1 then -1
      else 1 / t - (1 - t ^ 2) / t ^ 2 * Real.artanh t :=
  rfl

/-- `gamma` vanishes at `0`. -/
@[simp]
theorem gamma_zero : gamma 0 = 0 := by simp [gamma_def]

/-- `gamma` takes the value `1` at `1`. -/
@[simp]
theorem gamma_one : gamma 1 = 1 := by simp [gamma_def]

/-- `gamma` takes the value `-1` at `-1`. -/
theorem gamma_neg_one : gamma (-1) = -1 := by simp [gamma_def]; norm_num

/-- Explicit formula for `gamma t` away from `0`, `1`, and `-1`. -/
theorem gamma_of_ne {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    gamma t = 1 / t - (1 - t ^ 2) / t ^ 2 * Real.artanh t := by
  simp [gamma_def, ht0, ht1, htm1]

/-- Explicit formula for `gamma t` on `(-1, 1) \ {0}`. -/
theorem gamma_of_mem_Ioo_ne {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    gamma t = 1 / t - (1 - t ^ 2) / t ^ 2 * Real.artanh t :=
  gamma_of_ne ht0 ht.2.ne ht.1.ne'

/-- `gamma` is an odd function on all of `ℝ`. -/
@[simp]
theorem gamma_neg (t : ℝ) : gamma (-t) = -gamma t := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne t 1 with rfl | ht1; · simp [gamma_neg_one]
  rcases eq_or_ne t (-1) with rfl | htm1; · simp [gamma_neg_one]
  have hnt0 : -t ≠ 0 := neg_ne_zero.mpr ht0
  have hnt1 : -t ≠ 1 := fun h => htm1 (neg_eq_iff_eq_neg.mp h)
  have hntm1 : -t ≠ -1 := fun h => ht1 (neg_inj.mp h)
  rw [gamma_of_ne hnt0 hnt1 hntm1, gamma_of_ne ht0 ht1 htm1, Real.artanh_neg_eq_neg_artanh]
  ring

/-! ### Half-Angle Cotangent Form `G(x)` -/

/-- The half-angle cotangent form `G(x) = (x ^ 4 - 1 - 4 * x ^ 2 * log x) / (x ^ 2 - 1) ^ 2`
for `x ≠ 1`, extended by `G(1) = 0`. -/
noncomputable def halfAngleGamma (x : ℝ) : ℝ :=
  if x = 1 then 0 else (x ^ 4 - 1 - 4 * x ^ 2 * Real.log x) / (x ^ 2 - 1) ^ 2

/-- Definitional unfolding of `halfAngleGamma`. -/
theorem halfAngleGamma_def (x : ℝ) :
    halfAngleGamma x =
      if x = 1 then 0 else (x ^ 4 - 1 - 4 * x ^ 2 * Real.log x) / (x ^ 2 - 1) ^ 2 :=
  rfl

/-- `halfAngleGamma` vanishes at `1`. -/
@[simp]
theorem halfAngleGamma_one : halfAngleGamma 1 = 0 := by simp [halfAngleGamma_def]

/-- Explicit formula for `halfAngleGamma x` when `x ≠ 1`. -/
theorem halfAngleGamma_of_ne {x : ℝ} (hx : x ≠ 1) :
    halfAngleGamma x = (x ^ 4 - 1 - 4 * x ^ 2 * Real.log x) / (x ^ 2 - 1) ^ 2 := by
  simp [halfAngleGamma_def, hx]

/-- For every angle `θ ∈ (0, π)`, `Γ(cos θ) = G(cot(θ / 2))`. -/
theorem gamma_cos_eq_halfAngleGamma {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    gamma (Real.cos θ) = halfAngleGamma (Real.cot (θ / 2)) := by
  set x := Real.cot (θ / 2)
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx_def : x = Real.cos (θ / 2) / Real.sin (θ / 2) := Real.cot_eq_cos_div_sin (θ / 2)
  have hxpos : 0 < x := hx_def ▸ div_pos hcos hsin
  have hcos_eq : Real.cos θ = (x ^ 2 - 1) / (x ^ 2 + 1) := by
    have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      ring_nf at this ⊢
      linarith
    have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ / 2)
    rw [h1, hx_def]
    field_simp [hsin.ne']
    nlinarith
  rcases eq_or_ne x 1 with hx1 | hx1
  · have hcos0 : Real.cos θ = 0 := by rw [hcos_eq, hx1]; norm_num
    rw [hcos0, hx1, gamma_zero, halfAngleGamma_one]
  · have hx2_ne : x ^ 2 - 1 ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp (by linear_combination h : (x - 1) * (x + 1) = 0) with hsub | hadd
      · exact hx1 (sub_eq_zero.mp hsub)
      · linarith
    have hx2p1_pos : 0 < x ^ 2 + 1 := by positivity
    have ht0 : Real.cos θ ≠ 0 := hcos_eq ▸ div_ne_zero hx2_ne hx2p1_pos.ne'
    have ht1 : Real.cos θ ≠ 1 := by
      rw [hcos_eq, ne_eq, div_eq_one_iff_eq hx2p1_pos.ne']
      linarith
    have htm1 : Real.cos θ ≠ -1 := by
      rw [hcos_eq]
      intro h
      have h1 := (div_eq_iff hx2p1_pos.ne').mp h
      nlinarith
    have hratio : (1 + Real.cos θ) / (1 - Real.cos θ) = x ^ 2 := by
      rw [hcos_eq]; field_simp [hx2p1_pos.ne']; ring
    have hartanh : Real.artanh (Real.cos θ) = Real.log x := by
      rw [Real.artanh_eq_half_log ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, hratio, sq,
        Real.log_mul hxpos.ne' hxpos.ne']
      ring
    rw [gamma_of_ne ht0 ht1 htm1, halfAngleGamma_of_ne hx1, hartanh, hcos_eq]
    field_simp [hx2_ne, hx2p1_pos.ne']
    ring

/-! ### Value at `1 / 2` and the Sharp Inequality Constant `κ` -/

/-- The equilateral specialization `Γ(1 / 2) = 2 - (3 / 2) * log 3`. -/
theorem gamma_half : gamma (1 / 2 : ℝ) = 2 - 3 / 2 * Real.log 3 := by
  have hartanh : Real.artanh (1 / 2 : ℝ) = 1 / 2 * Real.log 3 := by
    rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
    norm_num
  rw [gamma_of_ne (by norm_num) (by norm_num) (by norm_num), hartanh]
  ring

/-- The extremal constant `κ = 10 - 9 * log 3` appearing in the sharp triangle inequality
`Γ(cos A) + Γ(cos B) + Γ(cos C) ≥ 1 + κ * (r / R)`. -/
noncomputable def kappa : ℝ :=
  10 - 9 * Real.log 3

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def : kappa = 10 - 9 * Real.log 3 :=
  rfl

/-! ### Power Series Expansion of `artanh` and `Γ` on `(-1, 1)` -/

/-- The power series `artanh t = ∑' n, t ^ (2 * n + 1) / (2 * n + 1)` for `|t| < 1`. -/
theorem hasSum_artanh {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => t ^ (2 * n + 1) / (2 * n + 1 : ℝ)) (Real.artanh t) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
  have h1 : 0 < 1 + t := by linarith [ht'.1]
  have h2 : 0 < 1 - t := by linarith [ht'.2]
  have hlog : Real.artanh t = (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) := by
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self ht'), Real.log_div h1.ne' h2.ne']
  rw [hlog]
  refine ((Real.hasSum_log_sub_log_of_abs_lt_one ht).mul_left (1 / 2 : ℝ)).congr_fun fun n => ?_
  ring

/-- The power series `Γ(t) = ∑' n, 2 * t ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 3))` for
`|t| < 1`. -/
theorem hasSum_gamma {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => 2 * t ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (2 * n + 3))) (gamma t) := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp [hasSum_zero]
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
  have h0 := hasSum_artanh ht
  have hshift :
      HasSum (fun n : ℕ => t ^ (2 * (n + 1) + 1) / (2 * (n + 1) + 1 : ℝ))
        (Real.artanh t - t) := by
    have h0' :
        HasSum (fun k : ℕ => t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          ((Real.artanh t - t) +
            ∑ i ∈ Finset.range 1, t ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by
      simpa using h0
    simpa [Nat.cast_add] using
      (hasSum_nat_add_iff (f := fun k : ℕ => t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) 1).mpr h0'
  have hdiv := ((h0.mul_left (t ^ 2)).sub hshift).div_const (t ^ 2)
  have hval : (t ^ 2 * Real.artanh t - (Real.artanh t - t)) / t ^ 2 = gamma t := by
    rw [gamma_of_mem_Ioo_ne ht' ht0]
    field_simp [ht0]
    ring
  rw [hval] at hdiv
  refine hdiv.congr_fun fun n => ?_
  have hn1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hn3 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
  have hpow : t ^ (2 * (n + 1) + 1) = t ^ 2 * t ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add]
  rw [hpow]
  field_simp [ht0, hn1, hn3]
  ring

/-! ### Quantitative Bounds on `κ` -/

private lemma log_three_eq_two_artanh_half : Real.log 3 = 2 * Real.artanh (1 / 2 : ℝ) := by
  rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
  norm_num [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num]
  ring

private lemma log_three_lt_ten_ninths : Real.log 3 < 10 / 9 := by
  rw [log_three_eq_two_artanh_half]
  let a : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hsum : HasSum a (Real.artanh (1 / 2 : ℝ)) := hasSum_artanh (by norm_num)
  have htail : HasSum (fun n : ℕ => a (n + 1)) (Real.artanh (1 / 2 : ℝ) - 1 / 2) := by
    rw [hasSum_nat_add_iff (f := a) 1]; simpa [a] using hsum
  have hgeom : HasSum (fun n : ℕ => (1 / 24 : ℝ) * (1 / 4 : ℝ) ^ n) (1 / 18 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 24 : ℝ) using 1
    norm_num
  have hle : ∀ n : ℕ, a (n + 1) ≤ (1 / 24 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n; dsimp [a]
    have hpow : (1 / 2 : ℝ) ^ (2 * (n + 1) + 1) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := by
      rw [show 2 * (n + 1) + 1 = 3 + 2 * n by omega, pow_add, pow_mul]; norm_num
    rw [hpow]
    have hden : (3 : ℝ) ≤ 2 * (n + 1) + 1 := by exact_mod_cast (show 3 ≤ 2 * (n + 1) + 1 by omega)
    push_cast at hden ⊢
    calc (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n / (2 * ((n : ℝ) + 1) + 1)
        ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (1 / 24 : ℝ) * (1 / 4 : ℝ) ^ n := by ring
  have hlt : a (1 + 1) < (1 / 24 : ℝ) * (1 / 4 : ℝ) ^ 1 := by dsimp [a]; norm_num
  have htail_lt :=
    hgeom.summable.tsum_lt_tsum_of_nonneg (fun _ => by dsimp [a]; positivity) hle hlt
  rw [htail.tsum_eq, hgeom.tsum_eq] at htail_lt
  linarith

private lemma seventy_nine_div_seventy_two_lt_log_three : (79 / 72 : ℝ) < Real.log 3 := by
  rw [log_three_eq_two_artanh_half]
  let a : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hsum : HasSum a (Real.artanh (1 / 2 : ℝ)) := hasSum_artanh (by norm_num)
  have htail :
      HasSum (fun n : ℕ => a (n + 5)) (Real.artanh (1 / 2 : ℝ) - ∑ i ∈ Finset.range 5, a i) := by
    rw [hasSum_nat_add_iff (f := a) 5]; simpa [sub_add_cancel] using hsum
  have htail_nonneg : 0 ≤ Real.artanh (1 / 2 : ℝ) - ∑ i ∈ Finset.range 5, a i := by
    rw [← htail.tsum_eq]; exact tsum_nonneg fun n => by dsimp [a]; positivity
  have hcalc : (∑ i ∈ Finset.range 5, a i) = 88583 / 161280 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [a]; norm_num
  have hnum : (79 / 72 : ℝ) < 2 * (88583 / 161280) := by norm_num
  linarith [htail_nonneg, hcalc, hnum]

/-- Positivity of `κ = 10 - 9 * log 3`. -/
theorem kappa_pos : 0 < kappa := by rw [kappa_def]; linarith [log_three_lt_ten_ninths]

/-- Upper bound `κ < 1 / 8`. -/
theorem kappa_lt_one_eighth : kappa < 1 / 8 := by
  rw [kappa_def]; linarith [seventy_nine_div_seventy_two_lt_log_three]

/-! ### Smoothness on `(-1, 1)` and Continuity on `[-1, 1]` -/

private noncomputable def gammaCoeff (m : ℕ) : ℝ :=
  if Odd m then 2 / ((m : ℝ) * (m + 2)) else 0

private noncomputable def gammaSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ gammaCoeff

private lemma one_le_gammaSeries_radius : (1 : ENNReal) ≤ gammaSeries.radius := by
  refine FormalMultilinearSeries.le_radius_of_bound gammaSeries 2 (r := 1) fun m => ?_
  rw [NNReal.coe_one, one_pow, mul_one, gammaSeries, FormalMultilinearSeries.ofScalars_norm]
  dsimp [gammaCoeff]
  split_ifs with hm
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.pos
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (by nlinarith)
  · simp

private lemma gammaSeries_sum_eq {t : ℝ} (ht : |t| < 1) : gammaSeries.sum t = gamma t := by
  let f : ℕ → ℝ := fun m => gammaSeries m (fun _ => t)
  let g : ℕ → ℝ := fun n => 2 * t ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (2 * n + 3))
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => 2 * |t| ^ m)
      ((hasSum_geometric_of_lt_one (abs_nonneg t) ht).summable.mul_left 2) fun m => ?_
    dsimp [f, gammaSeries]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, abs_mul, abs_pow]
    dsimp [gammaCoeff]
    split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.pos
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) (by nlinarith)) (by positivity)
    · simp
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N), f m = ∑ n ∈ Finset.range N, g n := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have heven : f (2 * N) = 0 := by simp [f, gammaSeries, gammaCoeff]
      have hodd : f (2 * N + 1) = g N := by
        have h1 : f (2 * N + 1) = gammaCoeff (2 * N + 1) * t ^ (2 * N + 1) := by
          simp [f, gammaSeries, smul_eq_mul, mul_comm]
        rw [h1]; dsimp [gammaCoeff, g]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨N, rfl⟩))]; push_cast; ring
      rw [heven, hodd, add_zero]
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have ht1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (2 * N), f m) atTop (𝓝 (gammaSeries.sum t)) :=
    hf_sum.hasSum.tendsto_sum_nat.comp h2N
  have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n) atTop (𝓝 (gamma t)) :=
    (hasSum_gamma ht).tendsto_sum_nat
  simp_rw [hpartial] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma hasFPowerSeriesOnBall_gamma : HasFPowerSeriesOnBall gamma gammaSeries 0 1 := by
  have h0 : HasFPowerSeriesOnBall gammaSeries.sum gammaSeries 0 1 :=
    (gammaSeries.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one one_le_gammaSeries_radius)).mono
      zero_lt_one one_le_gammaSeries_radius
  refine h0.congr fun t ht => ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at ht
  exact gammaSeries_sum_eq ht

/-- `gamma` is infinitely differentiable (`C^∞`) on `(-1, 1)`. -/
theorem contDiffOn_gamma_Ioo : ContDiffOn ℝ ⊤ gamma (Ioo (-1 : ℝ) 1) := by
  have hball : Metric.eball (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t; rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      mem_Ioo, abs_lt]
  have han : AnalyticOnNhd ℝ gamma (Ioo (-1 : ℝ) 1) := by
    rw [← hball]; exact hasFPowerSeriesOnBall_gamma.analyticOnNhd
  exact han.contDiffOn_of_completeSpace

private lemma continuousWithinAt_gamma_one : ContinuousWithinAt gamma (Icc (-1 : ℝ) 1) 1 := by
  let g : ℝ → ℝ := fun t =>
    1 / t - (1 + t) / (2 * t ^ 2) * ((1 - t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t))
  have hg_cont : ContinuousAt g 1 := by
    refine (continuousAt_const.div continuousAt_id one_ne_zero).sub
      (((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.mul (continuousAt_id.pow 2)) (by norm_num)).mul
        (((continuousAt_const.sub continuousAt_id).mul
          (ContinuousAt.comp (f := fun t : ℝ => 1 + t) (g := Real.log)
            (Real.continuousAt_log (by norm_num)) (continuousAt_const.add continuousAt_id))).sub
          (Real.continuous_mul_log.continuousAt.comp (continuousAt_const.sub continuousAt_id))))
  have heq : gamma =ᶠ[𝓝[<] (1 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1t_pos : 0 < 1 + t := by linarith [ht_mem.1]
    have h1mt_pos : 0 < 1 - t := by linarith [ht_mem.2]
    rw [gamma_of_mem_Ioo_ne ht_mem ht.1.ne',
      Real.artanh_eq_half_log (Ioo_subset_Icc_self ht_mem),
      Real.log_div h1t_pos.ne' h1mt_pos.ne']
    dsimp [g]; field_simp [ht.1.ne']; ring
  have hlt : Tendsto gamma (𝓝[<] (1 : ℝ)) (𝓝 (gamma 1)) := by
    rw [← (by dsimp [g]; simp [gamma_one] : g 1 = gamma 1)]
    exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  rw [ContinuousWithinAt, show Icc (-1 : ℝ) 1 = Ici (-1) ∩ Iic 1 from rfl,
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 1))),
    ← Set.Iio_union_right, nhdsWithin_union, tendsto_sup]
  exact ⟨hlt, by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds gamma 1⟩

private lemma continuousWithinAt_gamma_neg_one :
    ContinuousWithinAt gamma (Icc (-1 : ℝ) 1) (-1) := by
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 : ContinuousWithinAt gamma (Icc (-1 : ℝ) 1) (-(-1 : ℝ)) := by
    simpa using continuousWithinAt_gamma_one
  exact ((h1.comp continuous_neg.continuousWithinAt hneg).neg).congr
    (fun t _ => by simp) (by simp)

/-- `gamma` is continuous on the closed interval `[-1, 1]`. -/
theorem continuousOn_gamma_Icc : ContinuousOn gamma (Icc (-1 : ℝ) 1) := by
  intro t ht
  rcases eq_or_ne t (-1) with rfl | htm1; · exact continuousWithinAt_gamma_neg_one
  rcases eq_or_ne t 1 with rfl | ht1; · exact continuousWithinAt_gamma_one
  have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm htm1), lt_of_le_of_ne ht.2 ht1⟩
  have hcont : ContinuousAt gamma t :=
    contDiffOn_gamma_Ioo.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
  exact hcont.continuousWithinAt

/-! ### Explicit First Four Derivatives of `Γ` on `(-1, 1) \ {0}` -/

private lemma one_sub_sq_ne_zero_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    1 - t ^ 2 ≠ 0 :=
  (by nlinarith [ht.1, ht.2] : (0 : ℝ) < 1 - t ^ 2).ne'

private noncomputable def gammaDeriv1 (t : ℝ) : ℝ :=
  2 * (Real.artanh t - t) / t ^ 3

private noncomputable def gammaDeriv2 (t : ℝ) : ℝ :=
  2 * (3 - 2 * t ^ 2) / (t ^ 3 * (1 - t ^ 2)) - 6 / t ^ 4 * Real.artanh t

private noncomputable def gammaDeriv3 (t : ℝ) : ℝ :=
  24 / t ^ 5 * Real.artanh t - 4 * (3 * t ^ 4 - 10 * t ^ 2 + 6) / (t ^ 4 * (1 - t ^ 2) ^ 2)

private noncomputable def gammaDeriv4 (t : ℝ) : ℝ :=
  8 * (15 - 40 * t ^ 2 + 33 * t ^ 4 - 6 * t ^ 6) / (t ^ 5 * (1 - t ^ 2) ^ 3) -
    120 / t ^ 6 * Real.artanh t

/-- First derivative of `gamma` on `(-1, 1) \ {0}`. -/
theorem hasDerivAt_gamma {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gamma (2 * (Real.artanh t - t) / t ^ 3) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_Ioo ht.1
  have h1 := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0
  have hnum : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  have hf := h1.sub ((hnum.div hden (pow_ne_zero 2 ht0)).mul (Real.hasDerivAt_artanh ht.1))
  have hf' :
      HasDerivAt (fun x : ℝ => 1 / x - (1 - x ^ 2) / x ^ 2 * Real.artanh x)
        (2 * (Real.artanh t - t) / t ^ 3) t :=
    hf.congr_deriv (by
      dsimp only [Pi.div_apply, id_eq]
      field_simp [ht0, h1t2]
      ring)
  refine hf'.congr_of_eventuallyEq ?_
  have hopen : IsOpen (Ioo (-1 : ℝ) 1 \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  filter_upwards [hopen.mem_nhds ht] with x hx
  exact gamma_of_mem_Ioo_ne hx.1 hx.2

private lemma hasDerivAt_gammaDeriv1 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gammaDeriv1 (gammaDeriv2 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_Ioo ht.1
  have hnum : HasDerivAt (fun x : ℝ => 2 * (Real.artanh x - x)) (2 * ((1 - t ^ 2)⁻¹ - 1)) t :=
    ((Real.hasDerivAt_artanh ht.1).sub (hasDerivAt_id t)).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t :=
    (hasDerivAt_pow 3 t).congr_deriv (by ring)
  refine (hnum.div hden (pow_ne_zero 3 ht0)).congr_deriv ?_
  dsimp [gammaDeriv2]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gammaDeriv2 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gammaDeriv2 (gammaDeriv3 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_Ioo ht.1
  have hnum1 : HasDerivAt (fun x : ℝ => 2 * (3 - 2 * x ^ 2)) (-8 * t) t :=
    ((((hasDerivAt_pow 2 t).const_mul 2).const_sub 3).const_mul 2).congr_deriv (by ring)
  have hden1 :
      HasDerivAt (fun x : ℝ => x ^ 3 * (1 - x ^ 2))
        (3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (-2 * t)) t :=
    ((hasDerivAt_pow 3 t).congr_deriv (by ring)).mul
      (((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring))
  have h1 := hnum1.div hden1 (mul_ne_zero (pow_ne_zero 3 ht0) h1t2)
  have h2a := (hasDerivAt_const t (6 : ℝ)).div (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht0)
  refine (h1.sub (h2a.mul (Real.hasDerivAt_artanh ht.1))).congr_deriv ?_
  dsimp [gammaDeriv3]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gammaDeriv3 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gammaDeriv3 (gammaDeriv4 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_Ioo ht.1
  have h1a := (hasDerivAt_const t (24 : ℝ)).div (hasDerivAt_pow 5 t) (pow_ne_zero 5 ht0)
  have hnum2 :
      HasDerivAt (fun x : ℝ => 4 * (3 * x ^ 4 - 10 * x ^ 2 + 6))
        (4 * (12 * t ^ 3 - 20 * t)) t :=
    ((((((hasDerivAt_pow 4 t).const_mul 3).sub
      ((hasDerivAt_pow 2 t).const_mul 10)).add_const 6).const_mul 4)).congr_deriv (by ring)
  have hb0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
  have hb : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-2 * t)) t := by
    have hmul : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ 2))
        ((-2 * t) * (1 - t ^ 2) + (1 - t ^ 2) * (-2 * t)) t := hb0.mul hb0
    simpa only [← sq] using hmul.congr_deriv (by ring)
  have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t :=
    (hasDerivAt_pow 4 t).congr_deriv (by norm_num)
  have hden2 := hp4.mul hb
  have h2 := hnum2.div hden2 (mul_ne_zero (pow_ne_zero 4 ht0) (pow_ne_zero 2 h1t2))
  refine ((h1a.mul (Real.hasDerivAt_artanh ht.1)).sub h2).congr_deriv ?_
  dsimp [gammaDeriv4]
  field_simp [ht0, h1t2]
  ring

private lemma eventuallyEq_deriv_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1 \ {0}, HasDerivAt f (f' t) t) :
    ∀ t ∈ Ioo (-1 : ℝ) 1 \ {0}, deriv f =ᶠ[𝓝 t] f' := by
  intro t ht
  filter_upwards [(isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ht] with x hx
  exact (hf x hx).deriv

/-- First iterated derivative of `gamma` on `(-1, 1) \ {0}`. -/
theorem iteratedDeriv_gamma_one {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    iteratedDeriv 1 gamma t = 2 * (Real.artanh t - t) / t ^ 3 := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_gamma ht).deriv

/-- Second iterated derivative of `gamma` on `(-1, 1) \ {0}`. -/
theorem iteratedDeriv_gamma_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    iteratedDeriv 2 gamma t =
      2 * (3 - 2 * t ^ 2) / (t ^ 3 * (1 - t ^ 2)) - 6 / t ^ 4 * Real.artanh t := by
  rw [iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 1
      (eventuallyEq_deriv_of_hasDerivAt (f' := gammaDeriv1) (fun _ hx => hasDerivAt_gamma hx) t ht),
    iteratedDeriv_one]
  exact (hasDerivAt_gammaDeriv1 ht).deriv

/-- Third iterated derivative of `gamma` on `(-1, 1) \ {0}`. -/
theorem iteratedDeriv_gamma_three {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    iteratedDeriv 3 gamma t =
      24 / t ^ 5 * Real.artanh t -
        4 * (3 * t ^ 4 - 10 * t ^ 2 + 6) / (t ^ 4 * (1 - t ^ 2) ^ 2) := by
  rw [iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 2
      (eventuallyEq_deriv_of_hasDerivAt (f' := gammaDeriv1) (fun _ hx => hasDerivAt_gamma hx) t ht),
    iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 1
      (eventuallyEq_deriv_of_hasDerivAt (fun _ hx => hasDerivAt_gammaDeriv1 hx) t ht),
    iteratedDeriv_one]
  exact (hasDerivAt_gammaDeriv2 ht).deriv

/-- Fourth iterated derivative of `gamma` on `(-1, 1) \ {0}`. -/
theorem iteratedDeriv_gamma_four {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    iteratedDeriv 4 gamma t =
      8 * (15 - 40 * t ^ 2 + 33 * t ^ 4 - 6 * t ^ 6) / (t ^ 5 * (1 - t ^ 2) ^ 3) -
        120 / t ^ 6 * Real.artanh t := by
  rw [iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 3
      (eventuallyEq_deriv_of_hasDerivAt (f' := gammaDeriv1) (fun _ hx => hasDerivAt_gamma hx) t ht),
    iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 2
      (eventuallyEq_deriv_of_hasDerivAt (fun _ hx => hasDerivAt_gammaDeriv1 hx) t ht),
    iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 1
      (eventuallyEq_deriv_of_hasDerivAt (fun _ hx => hasDerivAt_gammaDeriv2 hx) t ht),
    iteratedDeriv_one]
  exact (hasDerivAt_gammaDeriv3 ht).deriv

end Papers.arxiv_2608_27491
