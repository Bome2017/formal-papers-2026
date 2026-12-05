module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2605_26482.Defs
public import Papers.arxiv_2605_26482.FinitenessSetup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Prime-power divisor sums and infinite-exponent limits

This module develops prime-power divisor sums `\sigma_{r,K,\chi}(\mathfrak{p}^a)` for finite
exponents `a : ℕ` and infinite exponent `a = \infty`, monotonicity, ratio bounds, and the
evaluation of `\sigma_{r,K,\chi}` at prime-power ideals from Sophie Zhu's paper *Connected
components of the ranges of twisted divisor functions on number fields*, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2605_26482.primePowerSum`, `Papers.arxiv_2605_26482.primePowerLimit`, and
  `Papers.arxiv_2605_26482.primePowerValue`: prime-power divisor sums
  `\sigma_{r,K,\chi}(\mathfrak{p}^a)` for `a : ℕ` and `a : ℕ∞`.
* `Papers.arxiv_2605_26482.idealDivisorSumReal_primeIdealPow`: evaluation of
  `\sigma_{r,K,\chi}` at prime-power ideals.

## Source correspondence

* Section 2 (`arXiv:2605.26482`, setup for Lemmas 2.3–2.5): `primePowerSum`,
  `primePowerLimit`, `primePowerValue`, and `idealDivisorSumReal_primeIdealPow`.
-/

@[expose] public section

open Filter Topology IsDedekindDomain
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-- Prime-power sum `\sigma_{r,K,\chi}(\mathfrak{p}^a)` for `a : ℕ`. -/
noncomputable def primePowerSum (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ k * (χ ((Ideal.absNorm 𝔭.asIdeal) ^ k)).re

theorem primePowerSum_def (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    primePowerSum r K χ 𝔭 a = ∑ k ∈ Finset.range (a + 1),
      ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ k * (χ ((Ideal.absNorm 𝔭.asIdeal) ^ k)).re :=
  rfl

@[simp]
theorem primePowerSum_zero (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    primePowerSum r K χ 𝔭 0 = 1 := by
  simp [primePowerSum_def]

/-- Infinite prime-power limit `\sigma_{r,K,\chi}(\mathfrak{p}^\infty)`. -/
noncomputable def primePowerLimit (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (1 - (χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹

theorem primePowerLimit_def (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    primePowerLimit r K χ 𝔭 =
      (1 - (χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ :=
  rfl

/-- Prime-power divisor factor indexed by `ℕ∞ = ℕ ∪ {∞}`. -/
noncomputable def primePowerValue (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ∞) : ℝ :=
  if a = ⊤ then primePowerLimit r K χ 𝔭 else primePowerSum r K χ 𝔭 a.toNat

@[simp]
theorem primePowerValue_coe (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    primePowerValue r K χ 𝔭 (a : ℕ∞) = primePowerSum r K χ 𝔭 a := by
  simp [primePowerValue]

@[simp]
theorem primePowerValue_top (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    primePowerValue r K χ 𝔭 ⊤ = primePowerLimit r K χ 𝔭 := by
  simp [primePowerValue]

theorem re_chi_pow_of_isReal {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    (n k : ℕ) :
    (χ (n ^ k)).re = ((χ n).re) ^ k := by
  have him : (χ n).im = 0 := hχ.im_eq_zero _
  have hpow : χ (n ^ k) = (χ n) ^ k := by simp only [map_pow]
  rw [hpow]
  have heq : χ n = (((χ n).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [heq, ← Complex.ofReal_pow]
  simp only [Complex.ofReal_re]

theorem primePowerSum_eq_geom_sum {r : ℝ} (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    primePowerSum r K χ 𝔭 a =
      ∑ k ∈ Finset.range (a + 1),
        ((χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ k := by
  rw [primePowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [re_chi_pow_of_isReal hχ, mul_pow, mul_comm]

theorem primePowerSum_eq_geom_closed {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    primePowerSum r K χ 𝔭 a =
      (1 - ((χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ (a + 1)) /
        (1 - (χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) := by
  rw [primePowerSum_eq_geom_sum K hχ]
  have hlt1 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  have hne : (χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) ≠ 1 := by
    rcases hχ.re_mem (Ideal.absNorm 𝔭.asIdeal) with h | h | h <;> rw [h] <;>
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm 𝔭.asIdeal)) (-r)]
  rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem primePowerSum_of_chi_re_eq_zero (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h0 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 0) (a : ℕ) :
    primePowerSum r K χ 𝔭 a = 1 := by
  rw [primePowerSum_eq_geom_sum K hχ, h0, zero_mul]
  simp [Finset.sum_range_succ']

theorem primePowerLimit_of_chi_re_eq_zero (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h0 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 0) :
    primePowerLimit r K χ 𝔭 = 1 := by
  simp [primePowerLimit_def, h0]

theorem primePowerSum_succ_of_chi_re_eq_one (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) (a : ℕ) :
    primePowerSum r K χ 𝔭 (a + 1) =
      primePowerSum r K χ 𝔭 a + ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ (a + 1) := by
  rw [primePowerSum_eq_geom_sum K hχ, primePowerSum_eq_geom_sum K hχ, h1, one_mul,
    Finset.sum_range_succ]

theorem primePowerSum_of_chi_re_eq_one {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) (a : ℕ) :
    primePowerSum r K χ 𝔭 a =
      (1 - ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ (a + 1)) /
        (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) := by
  rw [primePowerSum_eq_geom_closed hr K hχ, h1, one_mul]

theorem primePowerSum_pos {r : ℝ} (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    0 < primePowerSum r K χ 𝔭 a := by
  have hlt1 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  have hpos : 0 < (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) :=
    Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  rcases hχ.re_mem (Ideal.absNorm 𝔭.asIdeal) with h | h | h
  · rw [primePowerSum_eq_geom_closed hr K hχ, h, neg_one_mul, sub_neg_eq_add]
    have hpow_lt : ((-((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))) ^ (a + 1)) < 1 := by
      have habs : |(-((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))) ^ (a + 1)| < 1 := by
        rw [abs_pow, abs_neg, abs_of_pos hpos]
        exact pow_lt_one₀ hpos.le hlt1 (Nat.succ_ne_zero a)
      exact (abs_lt.mp habs).2
    exact div_pos (by linarith) (by linarith)
  · rw [primePowerSum_of_chi_re_eq_zero r K hχ h]; exact zero_lt_one
  · rw [primePowerSum_of_chi_re_eq_one hr K hχ h]
    exact div_pos (sub_pos.mpr (pow_lt_one₀ hpos.le hlt1 (Nat.succ_ne_zero a))) (sub_pos.mpr hlt1)

theorem primePowerLimit_pos {r : ℝ} (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 < primePowerLimit r K χ 𝔭 := by
  have hlt1 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  have hnn : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by positivity
  rw [primePowerLimit_def, inv_pos]
  rcases hχ.re_mem (Ideal.absNorm 𝔭.asIdeal) with h | h | h <;> rw [h] <;> linarith

theorem primePowerValue_pos {r : ℝ} (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ∞) :
    0 < primePowerValue r K χ 𝔭 a := by
  rcases eq_or_ne a ⊤ with rfl | hne
  · rw [primePowerValue_top]; exact primePowerLimit_pos hr K hχ 𝔭
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    rw [primePowerValue_coe]; exact primePowerSum_pos hr K hχ 𝔭 n

theorem tendsto_primePowerSum_atTop {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Tendsto (primePowerSum r K χ 𝔭) atTop (𝓝 (primePowerLimit r K χ 𝔭)) := by
  let q : ℝ := (χ (Ideal.absNorm 𝔭.asIdeal)).re * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hlt1 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  have hnn : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by positivity
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    rcases hχ.re_mem (Ideal.absNorm 𝔭.asIdeal) with h | h | h <;> simp [h] <;> linarith
  have hpow : Tendsto (fun a : ℕ ↦ q ^ (a + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq_norm).comp
      (tendsto_add_atTop_nat 1)
    exact hnorm.congr fun a ↦ by simp [norm_pow]
  have hlim : Tendsto (fun a : ℕ ↦ (1 - q ^ (a + 1)) / (1 - q)) atTop (𝓝 ((1 - 0) / (1 - q))) :=
    (tendsto_const_nhds.sub hpow).div_const (1 - q)
  rw [sub_zero, one_div] at hlim
  exact hlim.congr fun a ↦ (primePowerSum_eq_geom_closed hr K hχ 𝔭 a).symm

theorem one_le_primePowerSum_of_chi_re_eq_one {r : ℝ} (_hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) (a : ℕ) :
    1 ≤ primePowerSum r K χ 𝔭 a := by
  induction a with
  | zero => rw [primePowerSum_zero]
  | succ a ih =>
      rw [primePowerSum_succ_of_chi_re_eq_one r K hχ h1]
      exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem primePowerSum_strictMono_of_chi_re_eq_one {r : ℝ} (_hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) :
    StrictMono (primePowerSum r K χ 𝔭) := by
  refine strictMono_nat_of_lt_succ fun a ↦ ?_
  rw [primePowerSum_succ_of_chi_re_eq_one r K hχ h1]
  exact lt_add_of_pos_right _ (pow_pos (Real.rpow_pos_of_pos
    (TauCeti.absNorm_asIdeal_real_pos _) (-r)) (a + 1))

theorem primePowerSum_lt_primePowerLimit_of_chi_re_eq_one {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) (a : ℕ) :
    primePowerSum r K χ 𝔭 a < primePowerLimit r K χ 𝔭 := by
  have hmono := primePowerSum_strictMono_of_chi_re_eq_one hr K hχ h1
  have hle : primePowerSum r K χ 𝔭 (a + 1) ≤ primePowerLimit r K χ 𝔭 :=
    ge_of_tendsto (tendsto_primePowerSum_atTop hr K hχ 𝔭)
      (eventually_atTop.mpr ⟨a + 1, fun _ hb ↦ hmono.monotone hb⟩)
  exact (hmono (Nat.lt_succ_self a)).trans_le hle

theorem primePowerSum_ratio_le_one_add {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) (a : ℕ) :
    primePowerSum r K χ 𝔭 (a + 1) / primePowerSum r K χ 𝔭 a ≤
      1 + (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by
  let x : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hx0 : 0 ≤ x := by positivity
  have hsum_pos : 0 < primePowerSum r K χ 𝔭 a := primePowerSum_pos hr K hχ 𝔭 a
  rw [div_le_iff₀ hsum_pos, primePowerSum_succ_of_chi_re_eq_one r K hχ h1]
  have hle : x ^ (a + 1) ≤ x * primePowerSum r K χ 𝔭 a := by
    have hpow : x ^ a ≤ primePowerSum r K χ 𝔭 a := by
      rw [primePowerSum_eq_geom_sum K hχ, h1, one_mul]
      exact Finset.single_le_sum (f := fun k ↦ x ^ k) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self a))
    calc x ^ (a + 1) = x * x ^ a := by ring
      _ ≤ x * primePowerSum r K χ 𝔭 a := mul_le_mul_of_nonneg_left hpow hx0
  linarith

theorem primePowerSum_ratio_strictAnti_of_chi_re_eq_one {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = 1) :
    StrictAnti (fun a : ℕ ↦ primePowerSum r K χ 𝔭 (a + 1) / primePowerSum r K χ 𝔭 a) := by
  refine strictAnti_nat_of_succ_lt fun a ↦ ?_
  let x : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  have h0 : 0 < primePowerSum r K χ 𝔭 a := primePowerSum_pos hr K hχ 𝔭 a
  have h01 : 0 < primePowerSum r K χ 𝔭 (a + 1) := primePowerSum_pos hr K hχ 𝔭 (a + 1)
  have hs1 : primePowerSum r K χ 𝔭 (a + 1) = (1 - x ^ (a + 2)) / (1 - x) :=
    primePowerSum_of_chi_re_eq_one hr K hχ h1 (a + 1)
  have hs0 : primePowerSum r K χ 𝔭 a = (1 - x ^ (a + 1)) / (1 - x) :=
    primePowerSum_of_chi_re_eq_one hr K hχ h1 a
  have hs2 : primePowerSum r K χ 𝔭 (a + 2) = (1 - x ^ (a + 3)) / (1 - x) :=
    primePowerSum_of_chi_re_eq_one hr K hχ h1 (a + 2)
  rw [div_lt_div_iff₀ h01 h0, hs0, hs1, hs2]
  have hden : 0 < (1 - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx1)
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, div_lt_div_iff_of_pos_right hden]
  have hring : (1 - x ^ (a + 3)) * (1 - x ^ (a + 1)) - (1 - x ^ (a + 2)) * (1 - x ^ (a + 2)) =
      -(x ^ (a + 1)) * (1 - x) ^ 2 := by ring
  nlinarith [sq_pos_of_pos (sub_pos.mpr hx1), pow_pos hx0 (a + 1)]

theorem one_sub_le_primePowerSum_of_chi_re_eq_neg_one {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hm1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = -1) (a : ℕ) :
    1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) ≤ primePowerSum r K χ 𝔭 a := by
  let x : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  rw [primePowerSum_eq_geom_closed hr K hχ, hm1, neg_one_mul, sub_neg_eq_add,
    le_div_iff₀ (by linarith)]
  have hpow : (-x) ^ (a + 1) ≤ x ^ 2 := by
    rcases Nat.even_or_odd (a + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul, neg_sq, ← pow_mul]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
      · rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add]
        exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hx0 hx1.le)
    · rw [hk, Odd.neg_pow ⟨k, rfl⟩]
      exact (neg_nonpos.mpr (pow_nonneg hx0 _)).trans (sq_nonneg x)
  nlinarith

theorem primePowerSum_le_one_of_chi_re_eq_neg_one {r : ℝ} (hr : 0 < r)
    (K : Type*) [Field K] [NumberField K] {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hm1 : (χ (Ideal.absNorm 𝔭.asIdeal)).re = -1) (a : ℕ) :
    primePowerSum r K χ 𝔭 a ≤ 1 := by
  let x : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭) (neg_lt_zero.mpr hr)
  rw [primePowerSum_eq_geom_closed hr K hχ, hm1, neg_one_mul, sub_neg_eq_add,
    div_le_one (by linarith)]
  have hpow : -x ≤ (-x) ^ (a + 1) := by
    rcases Nat.even_or_odd (a + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul, neg_sq]
      exact (neg_nonpos.mpr hx0).trans (pow_nonneg (sq_nonneg x) k)
    · rw [hk, Odd.neg_pow ⟨k, rfl⟩]
      have hpow_le : x ^ (2 * k + 1) ≤ x := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx1.le)
      linarith
  linarith

/-- Evaluation of the real twisted divisor sum `\sigma_{r,K,\chi}` at a prime-power ideal
`\mathfrak{p}^a` equals `primePowerSum r K χ 𝔭 a`. -/
theorem idealDivisorSumReal_primeIdealPow (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    idealDivisorSumReal r K χ (𝔭.primeIdealPow a) = primePowerSum r K χ 𝔭 a := by
  classical
  rw [idealDivisorSumReal_def, primePowerSum_def]
  have hdiv_eq : divisorIdeals K (𝔭.primeIdealPow a) =
      (Finset.range (a + 1)).image 𝔭.primeIdealPow := by
    ext J
    rw [mem_divisorIdeals, Finset.mem_image, HeightOneSpectrum.coe_primeIdealPow]
    constructor
    · intro hdvd
      have hJne : (J : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.2
      have hP_prime : Prime 𝔭.asIdeal := Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime
      have hnf_le := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hJne (pow_ne_zero a 𝔭.ne_bot)).mp hdvd
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
        Multiset.nsmul_singleton] at hnf_le
      let k := (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 K))).card
      have hk_le : k ≤ a := (Multiset.card_le_card hnf_le).trans_eq (Multiset.card_replicate a _)
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 K)) =
          Multiset.replicate k (normalize 𝔭.asIdeal) := by
        rw [Multiset.eq_replicate]
        exact ⟨rfl, fun Q hQ ↦ Multiset.eq_of_mem_replicate (Multiset.mem_of_le hnf_le hQ)⟩
      have hd1 : (J : Ideal (𝓞 K)) ∣ 𝔭.asIdeal ^ k :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJne
          (pow_ne_zero k 𝔭.ne_bot)).mpr (by
          rw [hnf_eq, UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
            Multiset.nsmul_singleton])
      have hd2 : 𝔭.asIdeal ^ k ∣ (J : Ideal (𝓞 K)) :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero k 𝔭.ne_bot) hJne).mpr (by
          rw [hnf_eq, UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
            Multiset.nsmul_singleton])
      rw [← HeightOneSpectrum.coe_primeIdealPow] at hd1 hd2
      have hJeq : J = 𝔭.primeIdealPow k := Subtype.ext (le_antisymm
        (Ideal.dvd_iff_le.mp hd2) (Ideal.dvd_iff_le.mp hd1))
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hJeq.symm⟩
    · rintro ⟨k, hk, rfl⟩
      rw [HeightOneSpectrum.coe_primeIdealPow]
      exact pow_dvd_pow 𝔭.asIdeal (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [hdiv_eq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpowZ : ((Ideal.absNorm 𝔭.asIdeal ^ k : ℕ) : ZMod m) =
        (Ideal.absNorm 𝔭.asIdeal : ZMod m) ^ k := Nat.cast_pow _ _
    rw [HeightOneSpectrum.coe_primeIdealPow, map_pow, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (k : ℝ), hpowZ]
  · intro x _ y _ heq
    have hpow : 𝔭.asIdeal ^ x = 𝔭.asIdeal ^ y := by
      simpa only [HeightOneSpectrum.coe_primeIdealPow] using congrArg Subtype.val heq
    exact (Ideal.pow_right_strictAnti 𝔭.asIdeal 𝔭.ne_bot 𝔭.isMaximal.ne_top).injective hpow

end Papers.arxiv_2605_26482
