module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21719.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# RMS Slope Scaling Asymptotics

This module formalizes the three-regime RMS slope scaling asymptotics of Section 5, Proposition 3,
of Jouni J. Takalo, *Prime-Weighted Interference Patterns Inspired by the Euler Product*
(`arXiv:2602.21719`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.rmsSlopeIntegral` and
  `Papers.arxiv_2602_21719.isEquivalent_rmsSlopeSq_rmsSlopeIntegral`: Abel-summation asymptotic
  equivalence between `rmsSlopeSq P x` and `(1 / 2) * ∫_2^P u^{-2x} log u du` for `x ≤ 1 / 2`.
* Three-regime RMS slope scaling:
  - `x < 1 / 2`: `tendsto_rmsSlopeIntegral_div_of_lt_half`, `tendsto_rmsSlopeSq_div_of_lt_half`,
    `tendsto_sqrt_rmsSlopeSq_div_sub_half`, and `isTheta_sqrt_rmsSlopeSq_of_lt_half`;
  - `x = 1 / 2`: `tendsto_rmsSlopeIntegral_half_div_log_sq`, `tendsto_rmsSlopeSq_half_div_log_sq`,
    `tendsto_sqrt_rmsSlopeSq_half_div_log`, and `isTheta_sqrt_rmsSlopeSq_half`;
  - `x > 1 / 2`: `rmsSlopeSqLimit`, `summable_rmsSlopeSqLimit`, `rmsSlopeSqLimit_pos`,
    `rmsSlopeSq_le_rmsSlopeSqLimit`, `tendsto_rmsSlopeSq_of_half_lt`,
    `tendsto_sqrt_rmsSlopeSq_of_half_lt`, and `isTheta_sqrt_rmsSlopeSq_of_half_lt`.

## Source correspondence

* Section 5, Proposition 3 (`rmsSlopeIntegral`, `rmsSlopeSqLimit`, and three-regime RMS slope
  scaling): `Manuscript_1.tex`, lines 141–172.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21719

open Filter MeasureTheory Asymptotics
open scoped Topology

section SlopeAsymptotics

/-- Continuous integral approximation `(1 / 2) * ∫_2^P t^{-2x} log t dt` for `rmsSlopeSq P x`. -/
@[expose] noncomputable def rmsSlopeIntegral (P x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (2 : ℝ)..P, t ^ (-(2 * x)) * Real.log t

/-- Definitional unfolding of `rmsSlopeIntegral`. -/
theorem rmsSlopeIntegral_def (P x : ℝ) :
    rmsSlopeIntegral P x = (1 / 2 : ℝ) * ∫ t in (2 : ℝ)..P, t ^ (-(2 * x)) * Real.log t :=
  rfl

/-- Limiting mean-square slope `(1 / 2) * ∑_p p^{-2x} (log p)^2` in the over-damped regime
`x > 1 / 2`. -/
@[expose] noncomputable def rmsSlopeSqLimit (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' p : Nat.Primes, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2

/-- Definitional unfolding of `rmsSlopeSqLimit`. -/
theorem rmsSlopeSqLimit_def (x : ℝ) :
    rmsSlopeSqLimit x =
      (1 / 2 : ℝ) * ∑' p : Nat.Primes, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2 :=
  rfl

private noncomputable def slopeWeight (x t : ℝ) : ℝ :=
  t ^ (-(2 * x)) * Real.log t

private noncomputable def slopeWeightDeriv (x t : ℝ) : ℝ :=
  t ^ (-(2 * x) - 1) * (1 - 2 * x * Real.log t)

private lemma continuousOn_slopeWeight (x : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (slopeWeight x) (Set.Icc a b) := fun t ht ↦
  let ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht_pos.ne')).mul
    (Real.continuousAt_log ht_pos.ne')).continuousWithinAt

private lemma continuousOn_slopeWeightDeriv (x : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (slopeWeightDeriv x) (Set.Icc a b) := fun t ht ↦
  let ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht_pos.ne')).mul
    (continuousAt_const.sub (continuousAt_const.mul
      (Real.continuousAt_log ht_pos.ne')))).continuousWithinAt

private lemma hasDerivAt_slopeWeight (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (slopeWeight x) (slopeWeightDeriv x t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-(2 * x))) (-(2 * x) * t ^ (-(2 * x) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine (h1.mul (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
  have hmul : t ^ (-(2 * x)) * t⁻¹ = t ^ (-(2 * x) - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
  dsimp only [slopeWeightDeriv]; linear_combination hmul

section PrimeThetaHelper
open scoped NumberField

private lemma image_natGenerator_primesLE_rat (x : ℝ) :
    (TauCeti.primesLE ℚ x).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp only [Finset.mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hx0 : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hp_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma primeTheta_rat_eq_chebyshev_theta (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE,
    ← image_natGenerator_primesLE_rat x, Finset.sum_image fun v _ w _ h ↦ hinj h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Rat.HeightOneSpectrum.absNorm_asIdeal]

end PrimeThetaHelper

private lemma chebyshev_theta_isEquivalent_id :
    Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := by
  refine (TauCeti.primeIdealTheorem ℚ).2.1.congr_left (Eventually.of_forall ?_)
  exact primeTheta_rat_eq_chebyshev_theta

private lemma tendsto_theta_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')).mp
    chebyshev_theta_isEquivalent_id

private lemma integrableOn_theta_sub_self_mul_slopeWeightDeriv (x P : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.theta t - t) * slopeWeightDeriv x t)
      (Set.Icc 2 P) volume := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) else 0
  have hg : IntegrableOn (slopeWeightDeriv x) (Set.Icc 2 P) volume :=
    (continuousOn_slopeWeightDeriv x (by norm_num : (0 : ℝ) < 2)).integrableOn_Icc
  have hθ_int : IntegrableOn (fun t : ℝ ↦ slopeWeightDeriv x t * Chebyshev.theta t)
      (Set.Icc 2 P) volume :=
    (integrableOn_mul_sum_Icc (m := 0) c (by norm_num : (0 : ℝ) ≤ 2) hg).congr_fun
      (fun t _ ↦ by dsimp only; rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter])
      measurableSet_Icc
  have hid_int : IntegrableOn (fun t : ℝ ↦ slopeWeightDeriv x t * t) (Set.Icc 2 P) volume :=
    ((continuousOn_slopeWeightDeriv x (by norm_num : (0 : ℝ) < 2)).mul
      continuousOn_id).integrableOn_Icc
  exact (hθ_int.sub hid_int).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring)
    measurableSet_Icc

private lemma rmsSlopeSq_sub_rmsSlopeIntegral_eq (x : ℝ) {P : ℝ} (hP : 2 ≤ P) :
    rmsSlopeSq P x - rmsSlopeIntegral P x =
      (1 / 2 : ℝ) * ((Chebyshev.theta P - P) * slopeWeight x P + 2 * slopeWeight x 2 -
        ∫ t in (2 : ℝ)..P, (Chebyshev.theta t - t) * slopeWeightDeriv x t) := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) else 0
  have hf_int : IntegrableOn (deriv (slopeWeight x)) (Set.Icc 2 P) volume :=
    ((continuousOn_slopeWeightDeriv x (by norm_num : (0 : ℝ) < 2)).integrableOn_Icc).congr_fun
      (fun t ht ↦ (hasDerivAt_slopeWeight x (by linarith [ht.1])).deriv.symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (by simp [c, Nat.not_prime_zero])
    (by simp [c, Nat.not_prime_one]) P
    (fun t ht ↦ (hasDerivAt_slopeWeight x (by linarith [ht.1])).differentiableAt) hf_int
  have hSum_eq : ∑ k ∈ Finset.Icc 0 ⌊P⌋₊, slopeWeight x k * c k = 2 * rmsSlopeSq P x := by
    rw [rmsSlopeSq_def, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
      Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · simp only [c, slopeWeight, hk, ↓reduceIte]; ring
    · simp only [c, hk, ↓reduceIte, mul_zero]
  have hθ_int_eq : ∫ t in Set.Ioc (2 : ℝ) P,
      deriv (slopeWeight x) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_of_le hP]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hP] at ht
    rw [(hasDerivAt_slopeWeight x (by linarith [ht.1])).deriv, Chebyshev.theta_eq_sum_Icc,
      Finset.sum_filter]
  have hAbel' : 2 * rmsSlopeSq P x = slopeWeight x P * Chebyshev.theta P -
      ∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * Chebyshev.theta t := by
    rw [← hSum_eq, hAbel, hθ_int_eq, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hibp_deriv : ∀ t ∈ Set.uIcc (2 : ℝ) P,
      HasDerivAt (fun u : ℝ ↦ u * slopeWeight x u)
        (slopeWeight x t + t * slopeWeightDeriv x t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hP] at ht
    exact ((hasDerivAt_id t).fun_mul (hasDerivAt_slopeWeight x (by linarith [ht.1]))).congr_deriv
      (by simp only [id_eq]; ring)
  have hint_w : IntervalIntegrable (slopeWeight x) volume 2 P :=
    (continuousOn_slopeWeight x (by norm_num : (0 : ℝ) < 2)).intervalIntegrable_of_Icc hP
  have hint_tw' : IntervalIntegrable (fun t : ℝ ↦ t * slopeWeightDeriv x t) volume 2 P :=
    (continuousOn_id.mul (continuousOn_slopeWeightDeriv x
      (by norm_num : (0 : ℝ) < 2))).intervalIntegrable_of_Icc hP
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp_deriv (hint_w.add hint_tw')
  rw [intervalIntegral.integral_add hint_w hint_tw'] at hFTC
  have hint_tw_eq : ∫ t in (2 : ℝ)..P, t * slopeWeightDeriv x t =
      ∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * t :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hIBP : ∫ t in (2 : ℝ)..P, slopeWeight x t =
      P * slopeWeight x P - 2 * slopeWeight x 2 - ∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * t := by
    rw [← hint_tw_eq]; linarith
  have hint_sub : (∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * Chebyshev.theta t) -
      (∫ t in (2 : ℝ)..P, slopeWeightDeriv x t * t) =
      ∫ t in (2 : ℝ)..P, (Chebyshev.theta t - t) * slopeWeightDeriv x t := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ slopeWeightDeriv x t * Chebyshev.theta t)
        volume 2 P := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hP]
      have hg : IntegrableOn (slopeWeightDeriv x) (Set.Icc 2 P) volume :=
        (continuousOn_slopeWeightDeriv x (by norm_num : (0 : ℝ) < 2)).integrableOn_Icc
      exact (integrableOn_mul_sum_Icc (m := 0) c (by norm_num : (0 : ℝ) ≤ 2) hg).congr_fun
        (fun t _ ↦ by dsimp only; rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter])
        measurableSet_Icc
    have h2 : IntervalIntegrable (fun t : ℝ ↦ slopeWeightDeriv x t * t) volume 2 P :=
      ((continuousOn_slopeWeightDeriv x (by norm_num : (0 : ℝ) < 2)).mul
        continuousOn_id).intervalIntegrable_of_Icc hP
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [rmsSlopeIntegral_def]
  change rmsSlopeSq P x - (1 / 2 : ℝ) * ∫ t in (2 : ℝ)..P, slopeWeight x t = _
  linarith

private lemma rmsSlopeIntegral_eq_of_lt_half {x : ℝ} (hx : x < 1 / 2) {P : ℝ} (hP : 2 ≤ P) :
    rmsSlopeIntegral P x =
      (1 / 2 : ℝ) * (P ^ (1 - 2 * x) * (Real.log P / (1 - 2 * x) - 1 / (1 - 2 * x) ^ 2) -
        2 ^ (1 - 2 * x) * (Real.log 2 / (1 - 2 * x) - 1 / (1 - 2 * x) ^ 2)) := by
  set β : ℝ := 1 - 2 * x
  have hβ : β ≠ 0 := by linarith
  let F : ℝ → ℝ := fun t ↦ t ^ β * (Real.log t / β - 1 / β ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) P, HasDerivAt F (t ^ (-(2 * x)) * Real.log t) t := by
    intro t ht; rw [Set.uIcc_of_le hP] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 := Real.hasDerivAt_rpow_const (p := β) (Or.inl ht_pos.ne')
    have h2 := ((Real.hasDerivAt_log ht_pos.ne').div_const β).sub_const (1 / β ^ 2)
    refine (h1.fun_mul h2).congr_deriv ?_
    have hpow1 : β - 1 = -(2 * x) := by dsimp only [β]; ring
    have hpow2 : t ^ β * t⁻¹ = t ^ (-(2 * x)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos,
        show β + -1 = -(2 * x) by dsimp only [β]; ring]
    have h11 : β * t ^ (-(2 * x)) * (Real.log t / β - 1 / β ^ 2) =
        t ^ (-(2 * x)) * Real.log t - t ^ (-(2 * x)) / β := by field_simp [hβ]
    have h22 : t ^ β * (t⁻¹ / β) = t ^ (-(2 * x)) / β := by rw [← mul_div_assoc, hpow2]
    rw [hpow1, h11, h22]; ring
  rw [rmsSlopeIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_slopeWeight x (by norm_num : (0 : ℝ) < 2)).intervalIntegrable_of_Icc hP)]

private lemma rmsSlopeIntegral_half_eq {P : ℝ} (hP : 2 ≤ P) :
    rmsSlopeIntegral P (1 / 2) = ((Real.log P) ^ 2 - (Real.log 2) ^ 2) / 4 := by
  let G : ℝ → ℝ := fun t ↦ (Real.log t) ^ 2 / 2
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) P,
      HasDerivAt G (t ^ (-(2 * (1 / 2 : ℝ))) * Real.log t) t := by
    intro t ht; rw [Set.uIcc_of_le hP] at ht
    refine (((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).pow 2).div_const 2).congr_deriv ?_
    rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one t]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [rmsSlopeIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_slopeWeight (1 / 2) (by norm_num : (0 : ℝ) < 2)).intervalIntegrable_of_Icc hP)]
  dsimp only [G]; ring

/-- Exact limit ratio for `rmsSlopeIntegral P x` when `x < 1 / 2`. -/
theorem tendsto_rmsSlopeIntegral_div_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    Tendsto (fun P : ℝ ↦ rmsSlopeIntegral P x / (P ^ (1 - 2 * x) * Real.log P))
      atTop (𝓝 (1 / (2 * (1 - 2 * x)))) := by
  set β : ℝ := 1 - 2 * x
  have hβ_pos : 0 < β := by linarith
  set C : ℝ := 2 ^ β * (Real.log 2 / β - 1 / β ^ 2) / 2
  have hEq : (fun P : ℝ ↦ rmsSlopeIntegral P x / (P ^ β * Real.log P)) =ᶠ[atTop]
      fun P : ℝ ↦ 1 / (2 * β) - 1 / (2 * β ^ 2 * Real.log P) - C / (P ^ β * Real.log P) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    rw [rmsSlopeIntegral_eq_of_lt_half hx hP]; dsimp only [C, β]
    field_simp [hβ_pos.ne', (Real.rpow_pos_of_pos (by linarith) β).ne',
      (Real.log_pos (by linarith)).ne']
  rw [tendsto_congr' hEq]
  have hlog : Tendsto (fun P : ℝ ↦ 1 / (2 * β ^ 2 * Real.log P)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
  have hC : Tendsto (fun P : ℝ ↦ C / (P ^ β * Real.log P)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hβ_pos).atTop_mul_atTop₀ Real.tendsto_log_atTop)
  simpa using (tendsto_const_nhds.sub hlog).sub hC

/-- Exact limit ratio for `rmsSlopeIntegral P (1 / 2)` relative to `(Real.log P) ^ 2`. -/
theorem tendsto_rmsSlopeIntegral_half_div_log_sq :
    Tendsto (fun P : ℝ ↦ rmsSlopeIntegral P (1 / 2) / (Real.log P) ^ 2) atTop (𝓝 (1 / 4)) := by
  have hEq : (fun P : ℝ ↦ rmsSlopeIntegral P (1 / 2) / (Real.log P) ^ 2) =ᶠ[atTop]
      fun P : ℝ ↦ 1 / 4 - (Real.log 2) ^ 2 / (4 * (Real.log P) ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    rw [rmsSlopeIntegral_half_eq hP]; field_simp [(Real.log_pos (by linarith)).ne']
  rw [tendsto_congr' hEq]
  have hpow : Tendsto (fun P : ℝ ↦ 4 * (Real.log P) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop).const_mul_atTop
      (by norm_num)
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow)

private lemma tendsto_rmsSlopeIntegral_atTop {x : ℝ} (hx : x ≤ 1 / 2) :
    Tendsto (fun P : ℝ ↦ rmsSlopeIntegral P x) atTop atTop := by
  rcases lt_or_eq_of_le hx with hx_lt | rfl
  · have hmul := (tendsto_rmsSlopeIntegral_div_of_lt_half hx_lt).pos_mul_atTop
      (div_pos one_pos (by linarith))
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * x)).atTop_mul_atTop₀ Real.tendsto_log_atTop)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    field_simp [(Real.rpow_pos_of_pos (by linarith) _).ne', (Real.log_pos (by linarith)).ne']
  · have hEq : (fun P : ℝ ↦ rmsSlopeIntegral P (1 / 2)) =ᶠ[atTop]
        fun P : ℝ ↦ ((Real.log P) ^ 2 + -(Real.log 2) ^ 2) / 4 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
      rw [rmsSlopeIntegral_half_eq hP]; ring
    rw [tendsto_congr' hEq]
    exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop).atTop_add
      tendsto_const_nhds).atTop_div_const (by norm_num)

/-- Asymptotic equivalence `rmsSlopeSq P x ~ rmsSlopeIntegral P x` as `P → ∞` for `x ≤ 1 / 2`. -/
theorem isEquivalent_rmsSlopeSq_rmsSlopeIntegral {x : ℝ} (hx : x ≤ 1 / 2) :
    (fun P : ℝ ↦ rmsSlopeSq P x) ~[atTop] (fun P : ℝ ↦ rmsSlopeIntegral P x) := by
  refine isEquivalent_of_tendsto_one ?_
  have hbd_ratio : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ P : ℝ in atTop,
      0 < rmsSlopeIntegral P x ∧ (P ^ (1 - 2 * x) * Real.log P) / rmsSlopeIntegral P x ≤ M := by
    rcases lt_or_eq_of_le hx with hx_lt | rfl
    · have hβ : 0 < 1 - 2 * x := by linarith
      have hinv : Tendsto (fun P : ℝ ↦ (P ^ (1 - 2 * x) * Real.log P) / rmsSlopeIntegral P x)
          atTop (𝓝 (2 * (1 - 2 * x))) := by
        simpa using ((tendsto_rmsSlopeIntegral_div_of_lt_half hx_lt).inv₀
          (by positivity : (1 / (2 * (1 - 2 * x))) ≠ 0)).congr'
          (Eventually.of_forall fun P ↦ inv_div _ _)
      refine ⟨2 * (1 - 2 * x) + 1, by linarith, ?_⟩
      filter_upwards [(tendsto_rmsSlopeIntegral_atTop hx).eventually (eventually_gt_atTop 0),
        hinv.eventually (Iio_mem_nhds (by linarith : 2 * (1 - 2 * x) < 2 * (1 - 2 * x) + 1))]
        with P hP1 hP2
      exact ⟨hP1, hP2.le⟩
    · have hlim : Tendsto (fun P : ℝ ↦ (P ^ (1 - 2 * (1 / 2 : ℝ)) * Real.log P) /
          rmsSlopeIntegral P (1 / 2)) atTop (𝓝 0) := by
        have hinv := (tendsto_rmsSlopeIntegral_half_div_log_sq.inv₀ (by norm_num)).congr'
          (Eventually.of_forall fun P ↦ inv_div _ _)
        have hmul := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul hinv
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
        simp only [Function.comp_apply]
        rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, one_mul]
        field_simp [(Real.log_pos (by linarith)).ne']
      refine ⟨1, le_rfl, ?_⟩
      filter_upwards [(tendsto_rmsSlopeIntegral_atTop le_rfl).eventually (eventually_gt_atTop 0),
        hlim.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with P hP1 hP2
      exact ⟨hP1, hP2.le⟩
  obtain ⟨M, _, hM⟩ := hbd_ratio
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε : ℝ := η / (3 * (M + 1 + |2 * x|))
  have hε : 0 < ε := by positivity
  have hθ_err : Tendsto (fun t : ℝ ↦ |Chebyshev.theta t / t - 1|) atTop (𝓝 0) := by
    simpa using (tendsto_theta_div_self_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm
  obtain ⟨T₀, hT₀_bd⟩ := eventually_atTop.mp (hθ_err.eventually (Iio_mem_nhds hε))
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp hM
  let T₁ : ℝ := max (max T₀ P₁) (Real.exp 1)
  have hT₁_ge_exp1 : Real.exp 1 ≤ T₁ := le_max_right _ _
  have hT₁_ge2 : 2 ≤ T₁ := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hT₁_ge_T₀ : T₀ ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  let C₀ : ℝ := (1 / 2 : ℝ) * (|2 * slopeWeight x 2| +
    ∫ t in (2 : ℝ)..T₁, |(Chebyshev.theta t - t) * slopeWeightDeriv x t|)
  obtain ⟨P₂, hP₂⟩ := eventually_atTop.mp ((tendsto_rmsSlopeIntegral_atTop hx).eventually
    (eventually_ge_atTop (3 * (C₀ + 1) / η)))
  refine ⟨max T₁ P₂, fun P hP ↦ ?_⟩
  have hP_ge_T₁ : T₁ ≤ P := (le_max_left _ _).trans hP
  have hP_ge2 : 2 ≤ P := by linarith
  have hP_pos : 0 < P := by linarith
  have hM_P := hP₁ P (((le_max_right _ _).trans (le_max_left _ _)).trans hP_ge_T₁)
  have hI_pos : 0 < rmsSlopeIntegral P x := hM_P.1
  have hint_err_all := integrableOn_theta_sub_self_mul_slopeWeightDeriv x P
  have hint_abs_2T₁ : IntervalIntegrable
      (fun t : ℝ ↦ |(Chebyshev.theta t - t) * slopeWeightDeriv x t|) volume 2 T₁ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₁_ge2).mpr
      (hint_err_all.mono_set (Set.Icc_subset_Icc_right hP_ge_T₁))).abs
  have hint_abs_T₁P : IntervalIntegrable
      (fun t : ℝ ↦ |(Chebyshev.theta t - t) * slopeWeightDeriv x t|) volume T₁ P :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hP_ge_T₁).mpr
      (hint_err_all.mono_set (Set.Icc_subset_Icc_left hT₁_ge2))).abs
  have hint_w_T₁P : IntervalIntegrable (slopeWeight x) volume T₁ P :=
    (continuousOn_slopeWeight x (by linarith : 0 < T₁)).intervalIntegrable_of_Icc hP_ge_T₁
  have hint_w_2T₁ : IntervalIntegrable (slopeWeight x) volume 2 T₁ :=
    (continuousOn_slopeWeight x (by norm_num : (0 : ℝ) < 2)).intervalIntegrable_of_Icc hT₁_ge2
  have htail_bd : ∫ t in T₁..P, |(Chebyshev.theta t - t) * slopeWeightDeriv x t| ≤
      ε * (1 + |2 * x|) * (2 * rmsSlopeIntegral P x) := by
    have hpt : ∀ t ∈ Set.Icc T₁ P,
        |(Chebyshev.theta t - t) * slopeWeightDeriv x t| ≤ ε * (1 + |2 * x|) * slopeWeight x t := by
      intro t ht; have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_ge1 : 1 ≤ Real.log t := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hT₁_ge_exp1.trans ht.1)
      have hθ_bd : |Chebyshev.theta t - t| ≤ ε * t := by
        have h1 := (hT₀_bd t (hT₁_ge_T₀.trans ht.1)).le
        rw [show Chebyshev.theta t / t - 1 = (Chebyshev.theta t - t) / t by field_simp [ht_pos.ne'],
          abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos] at h1; exact h1
      have hlin : |1 - 2 * x * Real.log t| ≤ (1 + |2 * x|) * Real.log t := by
        have hlogt_nn : 0 ≤ Real.log t := by linarith
        calc |1 - 2 * x * Real.log t|
            ≤ |1| + |2 * x * Real.log t| := abs_sub (1 : ℝ) (2 * x * Real.log t)
          _ = 1 + |2 * x| * Real.log t := by rw [abs_one, abs_mul, abs_of_nonneg hlogt_nn]
          _ ≤ Real.log t + |2 * x| * Real.log t := by linarith
          _ = (1 + |2 * x|) * Real.log t := by ring
      have hpow_eq : t * t ^ (-(2 * x) - 1) = t ^ (-(2 * x)) := by
        calc t * t ^ (-(2 * x) - 1) = t ^ (1 : ℝ) * t ^ (-(2 * x) - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (-(2 * x) - 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (-(2 * x)) := by ring_nf
      calc |(Chebyshev.theta t - t) * slopeWeightDeriv x t|
          = |Chebyshev.theta t - t| * (t ^ (-(2 * x) - 1) * |1 - 2 * x * Real.log t|) := by
            dsimp only [slopeWeightDeriv]
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        _ ≤ (ε * t) * (t ^ (-(2 * x) - 1) * ((1 + |2 * x|) * Real.log t)) := by gcongr
        _ = ε * (1 + |2 * x|) * slopeWeight x t := by
            dsimp only [slopeWeight]
            calc (ε * t) * (t ^ (-(2 * x) - 1) * ((1 + |2 * x|) * Real.log t))
                = ε * (1 + |2 * x|) * ((t * t ^ (-(2 * x) - 1)) * Real.log t) := by ring
              _ = ε * (1 + |2 * x|) * (t ^ (-(2 * x)) * Real.log t) := by rw [hpow_eq]
    have hw_nn : 0 ≤ ∫ t in (2 : ℝ)..T₁, slopeWeight x t :=
      intervalIntegral.integral_nonneg hT₁_ge2 fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Real.log_nonneg (by linarith [ht.1]))
    calc ∫ t in T₁..P, |(Chebyshev.theta t - t) * slopeWeightDeriv x t|
        ≤ ∫ t in T₁..P, ε * (1 + |2 * x|) * slopeWeight x t :=
          intervalIntegral.integral_mono_on hP_ge_T₁ hint_abs_T₁P (hint_w_T₁P.const_mul _) hpt
      _ = ε * (1 + |2 * x|) * ∫ t in T₁..P, slopeWeight x t :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ε * (1 + |2 * x|) * ∫ t in (2 : ℝ)..P, slopeWeight x t := by
          gcongr
          rw [← intervalIntegral.integral_add_adjacent_intervals hint_w_2T₁ hint_w_T₁P]
          linarith
      _ = ε * (1 + |2 * x|) * (2 * rmsSlopeIntegral P x) := by
          rw [rmsSlopeIntegral_def]
          change _ = ε * (1 + |2 * x|) * (2 * ((1 / 2 : ℝ) * ∫ t in (2 : ℝ)..P, slopeWeight x t))
          ring
  have hθP_bd :
      |(Chebyshev.theta P - P) * slopeWeight x P| ≤ ε * (P ^ (1 - 2 * x) * Real.log P) := by
    have h1 := (hT₀_bd P (hT₁_ge_T₀.trans hP_ge_T₁)).le
    rw [show Chebyshev.theta P / P - 1 = (Chebyshev.theta P - P) / P by field_simp [hP_pos.ne'],
      abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
    have hw_nn : 0 ≤ slopeWeight x P :=
      mul_nonneg (Real.rpow_nonneg hP_pos.le _) (Real.log_nonneg (by linarith))
    have hpow_eq : P * P ^ (-(2 * x)) = P ^ (1 - 2 * x) := by
      calc P * P ^ (-(2 * x)) = P ^ (1 : ℝ) * P ^ (-(2 * x)) := by rw [Real.rpow_one]
        _ = P ^ (1 + -(2 * x)) := (Real.rpow_add hP_pos _ _).symm
        _ = P ^ (1 - 2 * x) := by ring_nf
    rw [abs_mul, abs_of_nonneg hw_nn]
    calc |Chebyshev.theta P - P| * slopeWeight x P
        ≤ (ε * P) * slopeWeight x P := mul_le_mul_of_nonneg_right h1 hw_nn
      _ = ε * (P ^ (1 - 2 * x) * Real.log P) := by dsimp only [slopeWeight]; rw [← hpow_eq]; ring
  have hDiff_bd : |rmsSlopeSq P x - rmsSlopeIntegral P x| ≤
      (1 / 2 : ℝ) * ε * (P ^ (1 - 2 * x) * Real.log P) +
        ε * (1 + |2 * x|) * rmsSlopeIntegral P x + C₀ := by
    rw [rmsSlopeSq_sub_rmsSlopeIntegral_eq x hP_ge2, abs_mul, abs_of_nonneg (by norm_num)]
    have htri := (abs_sub _ _).trans (add_le_add
      (abs_add_le ((Chebyshev.theta P - P) * slopeWeight x P) (2 * slopeWeight x 2))
      (le_refl |∫ t in (2 : ℝ)..P, (Chebyshev.theta t - t) * slopeWeightDeriv x t|))
    have hint_abs_bd : |∫ t in (2 : ℝ)..P, (Chebyshev.theta t - t) * slopeWeightDeriv x t| ≤
        (∫ t in (2 : ℝ)..T₁, |(Chebyshev.theta t - t) * slopeWeightDeriv x t|) +
          ε * (1 + |2 * x|) * (2 * rmsSlopeIntegral P x) :=
      (intervalIntegral.abs_integral_le_integral_abs hP_ge2).trans (by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_abs_2T₁ hint_abs_T₁P]
        exact add_le_add le_rfl htail_bd)
    calc (1 / 2 : ℝ) * |(Chebyshev.theta P - P) * slopeWeight x P + 2 * slopeWeight x 2 -
            ∫ t in (2 : ℝ)..P, (Chebyshev.theta t - t) * slopeWeightDeriv x t|
        ≤ (1 / 2 : ℝ) * (ε * (P ^ (1 - 2 * x) * Real.log P) + |2 * slopeWeight x 2| +
            ((∫ t in (2 : ℝ)..T₁, |(Chebyshev.theta t - t) * slopeWeightDeriv x t|) +
              ε * (1 + |2 * x|) * (2 * rmsSlopeIntegral P x))) := by
            gcongr; exact htri.trans (add_le_add (add_le_add hθP_bd le_rfl) hint_abs_bd)
      _ = (1 / 2 : ℝ) * ε * (P ^ (1 - 2 * x) * Real.log P) +
            ε * (1 + |2 * x|) * rmsSlopeIntegral P x + C₀ := by dsimp only [C₀]; ring
  have hC₀_div : C₀ / rmsSlopeIntegral P x < η / 3 := by
    rw [div_lt_iff₀ hI_pos]
    have hmul := mul_le_mul_of_nonneg_left (hP₂ P ((le_max_right _ _).trans hP))
      (by positivity : 0 ≤ η / 3)
    have hEq : η / 3 * (3 * (C₀ + 1) / η) = C₀ + 1 := by field_simp [hη.ne']
    linarith
  have hε_bd : (1 / 2 : ℝ) * ε * M + ε * (1 + |2 * x|) ≤ η / 3 := by
    dsimp only [ε]
    have hden : M + 1 + |2 * x| ≠ 0 := by positivity
    calc (1 / 2 : ℝ) * (η / (3 * (M + 1 + |2 * x|))) * M +
            (η / (3 * (M + 1 + |2 * x|))) * (1 + |2 * x|)
        = (η / 3) * (((1 / 2 : ℝ) * M + (1 + |2 * x|)) / (M + 1 + |2 * x|)) := by
            field_simp [hden]
      _ ≤ (η / 3) * 1 := by
          gcongr; exact (div_le_one (by positivity : 0 < M + 1 + |2 * x|)).mpr (by linarith)
      _ = η / 3 := mul_one _
  rw [Real.dist_eq, Pi.div_apply, show rmsSlopeSq P x / rmsSlopeIntegral P x - 1 =
    (rmsSlopeSq P x - rmsSlopeIntegral P x) / rmsSlopeIntegral P x by field_simp [hI_pos.ne'],
    abs_div, abs_of_pos hI_pos]
  calc |rmsSlopeSq P x - rmsSlopeIntegral P x| / rmsSlopeIntegral P x
      ≤ ((1 / 2 : ℝ) * ε * (P ^ (1 - 2 * x) * Real.log P) +
          ε * (1 + |2 * x|) * rmsSlopeIntegral P x + C₀) / rmsSlopeIntegral P x :=
        div_le_div_of_nonneg_right hDiff_bd hI_pos.le
    _ = (1 / 2 : ℝ) * ε * ((P ^ (1 - 2 * x) * Real.log P) / rmsSlopeIntegral P x) +
          ε * (1 + |2 * x|) + C₀ / rmsSlopeIntegral P x := by field_simp [hI_pos.ne']
    _ ≤ (1 / 2 : ℝ) * ε * M + ε * (1 + |2 * x|) + C₀ / rmsSlopeIntegral P x := by
        gcongr; exact hM_P.2
    _ < η := by linarith

/-- Exact limit ratio for `rmsSlopeSq P x` when `x < 1 / 2`. -/
theorem tendsto_rmsSlopeSq_div_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    Tendsto (fun P : ℝ ↦ rmsSlopeSq P x / (P ^ (1 - 2 * x) * Real.log P))
      atTop (𝓝 (1 / (2 * (1 - 2 * x)))) := by
  have heq : Tendsto (fun P : ℝ ↦ rmsSlopeSq P x / rmsSlopeIntegral P x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      (((tendsto_rmsSlopeIntegral_atTop hx.le).eventually (eventually_gt_atTop 0)).mono
        fun _ h ↦ h.ne')).mp (isEquivalent_rmsSlopeSq_rmsSlopeIntegral hx.le)
  have hmul := heq.mul (tendsto_rmsSlopeIntegral_div_of_lt_half hx)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [(tendsto_rmsSlopeIntegral_atTop hx.le).eventually (eventually_gt_atTop 0)]
    with P hP
  field_simp [hP.ne']

/-- Exact RMS slope scaling limit ratio in the high-energy regime `x < 1 / 2`. -/
theorem tendsto_sqrt_rmsSlopeSq_div_sub_half {x : ℝ} (hx : x < 1 / 2) :
    Tendsto
      (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P x) / (P ^ ((1 - 2 * x) / 2) * Real.sqrt (Real.log P)))
      atTop (𝓝 (1 / Real.sqrt (2 * (1 - 2 * x)))) := by
  have hsqrt := (tendsto_rmsSlopeSq_div_of_lt_half hx).sqrt
  rw [Real.sqrt_div (by positivity), Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
  have hP_pos : 0 < P := by linarith
  have hden : Real.sqrt (P ^ (1 - 2 * x) * Real.log P) =
      P ^ ((1 - 2 * x) / 2) * Real.sqrt (Real.log P) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hP_pos.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hP_pos.le, mul_one_div]
  rw [Real.sqrt_div (rmsSlopeSq_nonneg P x), hden]

/-- Two-sided RMS slope scaling `Real.sqrt (rmsSlopeSq P x) =Θ P ^ ((1 - 2 * x) / 2) * √(log P)`
for `x < 1 / 2`. -/
theorem isTheta_sqrt_rmsSlopeSq_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P x)) =Θ[atTop]
      (fun P : ℝ ↦ P ^ ((1 - 2 * x) / 2) * Real.sqrt (Real.log P)) :=
  (isTheta_of_div_tendsto_nhds_ne_zero (tendsto_sqrt_rmsSlopeSq_div_sub_half hx)
    (one_div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne')).symm

/-- Exact limit ratio for `rmsSlopeSq P (1 / 2)` relative to `(Real.log P) ^ 2`. -/
theorem tendsto_rmsSlopeSq_half_div_log_sq :
    Tendsto (fun P : ℝ ↦ rmsSlopeSq P (1 / 2) / (Real.log P) ^ 2) atTop (𝓝 (1 / 4)) := by
  have heq : Tendsto (fun P : ℝ ↦ rmsSlopeSq P (1 / 2) / rmsSlopeIntegral P (1 / 2)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      (((tendsto_rmsSlopeIntegral_atTop le_rfl).eventually (eventually_gt_atTop 0)).mono
        fun _ h ↦ h.ne')).mp (isEquivalent_rmsSlopeSq_rmsSlopeIntegral le_rfl)
  have hmul := heq.mul tendsto_rmsSlopeIntegral_half_div_log_sq
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [(tendsto_rmsSlopeIntegral_atTop le_rfl).eventually (eventually_gt_atTop 0)]
    with P hP
  field_simp [hP.ne']

/-- Exact RMS slope scaling limit ratio in the critical balance regime `x = 1 / 2`. -/
theorem tendsto_sqrt_rmsSlopeSq_half_div_log :
    Tendsto (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P (1 / 2)) / Real.log P) atTop (𝓝 (1 / 2)) := by
  have hsqrt := tendsto_rmsSlopeSq_half_div_log_sq.sqrt
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
  rw [Real.sqrt_div (rmsSlopeSq_nonneg P (1 / 2)), Real.sqrt_sq (Real.log_pos (by linarith)).le]

/-- Two-sided RMS slope scaling `Real.sqrt (rmsSlopeSq P (1 / 2)) =Θ Real.log` in the balance
regime `x = 1 / 2`. -/
theorem isTheta_sqrt_rmsSlopeSq_half :
    (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P (1 / 2))) =Θ[atTop] Real.log :=
  (isTheta_of_div_tendsto_nhds_ne_zero tendsto_sqrt_rmsSlopeSq_half_div_log (by norm_num)).symm

/-- In the over-damped regime `x > 1 / 2`, the prime series `∑_p p^{-2x} (log p)^2` is
unconditionally summable. -/
theorem summable_rmsSlopeSqLimit {x : ℝ} (hx : 1 / 2 < x) :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2) := by
  let ε : ℝ := (x - 1 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hdom : Summable (fun p : Nat.Primes ↦ (ε ^ 2)⁻¹ * (p : ℝ) ^ (-(x + 1 / 2))) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr (by linarith)).mul_left (ε ^ 2)⁻¹
  refine hdom.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hsq_le : (Real.log (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ (2 * ε) / ε ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
        (Real.log_le_rpow_div hp_pos.le hε) 2
      rw [div_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε) 2, ← Real.rpow_mul hp_pos.le] at h
      push_cast at h; rwa [mul_comm ε 2] at h
    calc (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2
        ≤ (p : ℝ) ^ (-(2 * x)) * ((p : ℝ) ^ (2 * ε) / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hp_pos.le _)
      _ = (ε ^ 2)⁻¹ * ((p : ℝ) ^ (-(2 * x)) * (p : ℝ) ^ (2 * ε)) := by ring
      _ = (ε ^ 2)⁻¹ * (p : ℝ) ^ (-(x + 1 / 2)) := by
          rw [← Real.rpow_add hp_pos, show -(2 * x) + 2 * ε = -(x + 1 / 2) by dsimp only [ε]; ring]

/-- In the over-damped regime `x > 1 / 2`, the limiting mean-square slope `rmsSlopeSqLimit x` is
strictly positive. -/
theorem rmsSlopeSqLimit_pos {x : ℝ} (hx : 1 / 2 < x) : 0 < rmsSlopeSqLimit x := by
  rw [rmsSlopeSqLimit_def]
  refine mul_pos (by norm_num) ((summable_rmsSlopeSqLimit hx).tsum_pos (fun p ↦ ?_)
    ⟨2, Nat.prime_two⟩ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (sq_pos_of_pos (Real.log_pos (by norm_num)))))
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)

private noncomputable def primesLEFinset (P : ℝ) : Finset Nat.Primes :=
  (Nat.primesLE ⌊P⌋₊).attach.map
    ⟨fun (p : {x : ℕ // x ∈ Nat.primesLE ⌊P⌋₊}) ↦ ⟨p.1, Nat.prime_of_mem_primesLE p.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun (q : Nat.Primes) ↦ (q : ℕ)) h)⟩

private lemma mem_primesLEFinset {P : ℝ} {p : Nat.Primes} :
    p ∈ primesLEFinset P ↔ (p : ℕ) ≤ ⌊P⌋₊ := by
  unfold primesLEFinset
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, _, rfl⟩
    exact (Nat.mem_primesLE.mp q.2).1
  · intro hle
    refine ⟨⟨p.1, Nat.mem_primesLE.mpr ⟨hle, p.prop⟩⟩, Finset.mem_attach _ _, ?_⟩
    cases p; rfl

private lemma rmsSlopeSq_eq_sum_primesLEFinset (P x : ℝ) :
    rmsSlopeSq P x =
      (1 / 2 : ℝ) * ∑ p ∈ primesLEFinset P, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2 := by
  rw [rmsSlopeSq_def]; congr 1
  rw [primesLEFinset, Finset.sum_map]
  exact (Finset.sum_attach (Nat.primesLE ⌊P⌋₊)
    (fun p ↦ (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2)).symm

/-- For `x > 1 / 2`, `rmsSlopeSq P x` is bounded above by `rmsSlopeSqLimit x` for every cutoff
`P`. -/
theorem rmsSlopeSq_le_rmsSlopeSqLimit (P : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    rmsSlopeSq P x ≤ rmsSlopeSqLimit x := by
  rw [rmsSlopeSq_eq_sum_primesLEFinset, rmsSlopeSqLimit_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (summable_rmsSlopeSqLimit hx).sum_le_tsum (primesLEFinset P) fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)

/-- For `x > 1 / 2`, `rmsSlopeSq P x` converges to `rmsSlopeSqLimit x` as `P → ∞`. -/
theorem tendsto_rmsSlopeSq_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    Tendsto (fun P : ℝ ↦ rmsSlopeSq P x) atTop (𝓝 (rmsSlopeSqLimit x)) := by
  have hsum : Tendsto
      (fun s : Finset Nat.Primes ↦ ∑ p ∈ s, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2)
      atTop (𝓝 (∑' p : Nat.Primes, (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2)) :=
    (summable_rmsSlopeSqLimit hx).hasSum
  have htend_fin : Tendsto primesLEFinset atTop atTop := by
    rw [Filter.tendsto_atTop]; intro s; rw [eventually_atTop]
    refine ⟨((s.sup fun p : Nat.Primes ↦ (p : ℕ) : ℕ) : ℝ), fun P hP p hp ↦ ?_⟩
    exact mem_primesLEFinset.mpr ((Finset.le_sup hp).trans (Nat.le_floor hP))
  have hcomp : Tendsto
      (fun P : ℝ ↦ (1 / 2 : ℝ) * ∑ p ∈ primesLEFinset P,
        (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑' p : Nat.Primes,
        (p : ℝ) ^ (-(2 * x)) * (Real.log (p : ℝ)) ^ 2)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hsum.comp htend_fin)
  rw [rmsSlopeSqLimit_def]
  simpa only [← rmsSlopeSq_eq_sum_primesLEFinset] using hcomp

/-- For `x > 1 / 2`, `Real.sqrt (rmsSlopeSq P x)` converges to the positive finite limit
`Real.sqrt (rmsSlopeSqLimit x)` as `P → ∞`. -/
theorem tendsto_sqrt_rmsSlopeSq_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    Tendsto (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P x)) atTop (𝓝 (Real.sqrt (rmsSlopeSqLimit x))) :=
  (tendsto_rmsSlopeSq_of_half_lt hx).sqrt

/-- Two-sided RMS slope scaling `Real.sqrt (rmsSlopeSq P x) =Θ 1` in the over-damped regime
`x > 1 / 2`. -/
theorem isTheta_sqrt_rmsSlopeSq_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P x)) =Θ[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hpos : Real.sqrt (rmsSlopeSqLimit x) ≠ 0 := (Real.sqrt_pos.mpr (rmsSlopeSqLimit_pos hx)).ne'
  have hdiv : Tendsto (fun P : ℝ ↦ Real.sqrt (rmsSlopeSq P x) / (1 : ℝ)) atTop
      (𝓝 (Real.sqrt (rmsSlopeSqLimit x))) := by
    simpa only [div_one] using tendsto_sqrt_rmsSlopeSq_of_half_lt hx
  exact (isTheta_of_div_tendsto_nhds_ne_zero hdiv hpos).symm

end SlopeAsymptotics

end Papers.arxiv_2602_21719
