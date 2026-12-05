module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT

/-!
# Branching Values and Beukers' Irrationality Criterion

This module formalizes the preliminary complex-analytic branching definition and Beukers'
irrationality criterion for power series with controlled rational denominators.

## Main declarations

- `Papers.«arxiv-2607.17123».IsBranchingValue`: branching value predicate on the open unit disk,
  with `isBranchingValue_def` and `@[simp, grind =] isBranchingValue_iff`.
- `Papers.«arxiv-2607.17123».lcmUpto_eventually_le_exp`: asymptotic upper bound
  `Nat.lcmUpto n < Real.exp ((1 + ε) * n)` derived from the classical Prime Number Theorem.
- `Papers.«arxiv-2607.17123».beukers_irrationality_criterion`: Beukers' irrationality criterion
  for linear combinations of `k` power series (stated for `k r : ℕ`, generalizing `k, r ≥ 1`;
  for `k = 0`, the hypotheses force `f₀` to be a polynomial, contradicting infinite support).
- `Papers.«arxiv-2607.17123».beukers_irrationality_criterion_of_radius_eq`: corollary stated with
  an explicit real radius of convergence `ρ > d * exp r`.
- `Papers.«arxiv-2607.17123».beukers_irrationality_criterion_one`: specialization to `k = 1`.
- `Papers.«arxiv-2607.17123».beukers_irrationality_criterion_one_of_radius_eq`: specialization to
  `k = 1` with an explicit real radius of convergence `ρ > d * exp r`.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 1, Definition (branching value, lines 94–106):
  `IsBranchingValue`.
- `main__2_.tex` (`arXiv:2607.17123v1`), Section 1, Proposition
  `\ref{prop: Beukers' irrationality criterion}` (lines 112–124):
  `beukers_irrationality_criterion`, `beukers_irrationality_criterion_of_radius_eq`,
  `beukers_irrationality_criterion_one`, `beukers_irrationality_criterion_one_of_radius_eq`.
-/

public noncomputable section

namespace Papers.arxiv_2607_17123

open Filter
open scoped Topology

/-- A complex number `t₀` is a branching value of `t : ℂ → ℂ` on the open unit disk if either
`t₀` lies outside `t '' Metric.ball (0 : ℂ) 1` or there exists a point `q₀` in the open unit
disk with `t q₀ = t₀` and `deriv t q₀ = 0`. -/
def IsBranchingValue (t : ℂ → ℂ) (t₀ : ℂ) : Prop :=
  t₀ ∉ t '' Metric.ball (0 : ℂ) 1 ∨
    ∃ q₀ ∈ Metric.ball (0 : ℂ) 1, t q₀ = t₀ ∧ deriv t q₀ = 0

/-- Definitional equality for `IsBranchingValue`. -/
theorem isBranchingValue_def (t : ℂ → ℂ) (t₀ : ℂ) :
    IsBranchingValue t t₀ =
      (t₀ ∉ t '' Metric.ball (0 : ℂ) 1 ∨
        ∃ q₀ ∈ Metric.ball (0 : ℂ) 1, t q₀ = t₀ ∧ deriv t q₀ = 0) := by
  rw [IsBranchingValue]

/-- Unfolding equivalence for `IsBranchingValue` in simplified norm form. -/
@[simp, grind =]
theorem isBranchingValue_iff (t : ℂ → ℂ) (t₀ : ℂ) :
    IsBranchingValue t t₀ ↔
      (¬∃ q₀ : ℂ, ‖q₀‖ < 1 ∧ t q₀ = t₀) ∨
        ∃ q₀ : ℂ, ‖q₀‖ < 1 ∧ t q₀ = t₀ ∧ deriv t q₀ = 0 := by
  simp [IsBranchingValue]

/-- For every `ε > 0`, `Nat.lcmUpto n < Real.exp ((1 + ε) * n)` holds for all sufficiently large
`n : ℕ`. -/
theorem lcmUpto_eventually_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) < Real.exp ((1 + ε) * n) := by
  obtain ⟨c, C, hc, _, hψ⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  have hlog : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hneg : Tendsto (fun y : ℝ ↦ -c * y) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun y ↦
      (neg_mul c y).symm
  have hexp :
      Tendsto (fun x : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (hneg.comp hlog)).const_mul C
  have hε_ev : ∀ᶠ n : ℕ in atTop, C * Real.exp (-c * Real.sqrt (Real.log n)) < ε :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp hexp).2 ε hε)
  filter_upwards [hε_ev, eventually_ge_atTop 2] with n hn_err hn2
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h_abs : |Chebyshev.psi n - n| ≤ C * n * Real.exp (-c * Real.sqrt (Real.log n)) :=
    hψ n hn2R
  have h_sub : Chebyshev.psi n - n ≤ C * Real.exp (-c * Real.sqrt (Real.log n)) * n := by
    have h1 := (le_abs_self (Chebyshev.psi n - n)).trans h_abs
    linarith
  have h_mul : C * Real.exp (-c * Real.sqrt (Real.log n)) * n < ε * n :=
    mul_lt_mul_of_pos_right hn_err hn_pos
  have h_psi : Chebyshev.psi n < (1 + ε) * n := by linarith
  rw [Chebyshev.psi_eq_log_lcmUpto] at h_psi
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos n
  calc
    (Nat.lcmUpto n : ℝ) = Real.exp (Real.log (Nat.lcmUpto n : ℝ)) := (Real.exp_log hlcm_pos).symm
    _ < Real.exp ((1 + ε) * n) := Real.exp_lt_exp.mpr h_psi

private lemma exists_int_mul_rat_eq {q : ℚ} {M : ℕ} (hdvd : q.den ∣ M) :
    ∃ z : ℤ, (M : ℝ) * (q : ℝ) = (z : ℝ) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hq : (M : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [mul_right_comm, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, mul_comm]
  exact_mod_cast hq

private lemma exists_common_den {k : ℕ} (p : Fin k → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i : Fin k, ∃ z : ℤ, (D : ℝ) * (p i : ℝ) = (z : ℝ) := by
  refine ⟨∏ i : Fin k, (p i).den, Finset.prod_pos fun i _ ↦ (p i).pos, fun i ↦ ?_⟩
  exact exists_int_mul_rat_eq (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private lemma coeff_linear_comb_int {k : ℕ} (f₀ : PowerSeries ℝ) (f : Fin k → PowerSeries ℝ)
    (d r D : ℕ) (θ : Fin k → ℝ) (hθ : ∀ i : Fin k, ∃ z : ℤ, (D : ℝ) * θ i = (z : ℝ))
    (hf₀ : ∀ n : ℕ, 1 ≤ n → ∃ q : ℚ, f₀.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (hf : ∀ i : Fin k, ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, (f i).coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℤ, (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r *
      (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).coeff n = (m : ℝ) := by
  choose w hw using hθ
  obtain ⟨q₀, hq₀, hdvd₀⟩ := hf₀ n hn
  obtain ⟨z₀, hz₀⟩ := exists_int_mul_rat_eq hdvd₀
  have hfi : ∀ i : Fin k, ∃ z : ℤ,
      ((d ^ n * Nat.lcmUpto n ^ r : ℕ) : ℝ) * (f i).coeff n = (z : ℝ) := by
    intro i
    obtain ⟨qᵢ, hqᵢ, hdvdᵢ⟩ := hf i n hn
    rw [hqᵢ]
    exact exists_int_mul_rat_eq hdvdᵢ
  choose z hz using hfi
  refine ⟨(D : ℤ) * z₀ + ∑ i : Fin k, w i * z i, ?_⟩
  have hcoeff : (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).coeff n =
      f₀.coeff n + ∑ i : Fin k, θ i * (f i).coeff n := by
    rw [map_add, map_sum]
    simp [PowerSeries.coeff_C_mul]
  rw [hcoeff]
  have hM : ((d ^ n * Nat.lcmUpto n ^ r : ℕ) : ℝ) =
      (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r := by push_cast; ring
  have h0 : (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * f₀.coeff n = (z₀ : ℝ) := by
    rw [← hM, hq₀, hz₀]
  have hi : ∀ i : Fin k,
      (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * (θ i * (f i).coeff n) =
        (w i : ℝ) * (z i : ℝ) := by
    intro i
    calc
      (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * (θ i * (f i).coeff n)
          = ((D : ℝ) * θ i) * (((d ^ n * Nat.lcmUpto n ^ r : ℕ) : ℝ) * (f i).coeff n) := by
            rw [hM]; ring
      _ = (w i : ℝ) * (z i : ℝ) := by rw [hw i, hz i]
  calc
    (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r *
        (f₀.coeff n + ∑ i : Fin k, θ i * (f i).coeff n)
        = (D : ℝ) * ((d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * f₀.coeff n) +
            ∑ i : Fin k,
              (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * (θ i * (f i).coeff n) := by
          rw [mul_add, Finset.mul_sum]; ring_nf
    _ = (D : ℝ) * (z₀ : ℝ) + ∑ i : Fin k, (w i : ℝ) * (z i : ℝ) := by
          rw [h0]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hi i
    _ = (((D : ℤ) * z₀ + ∑ i : Fin k, w i * z i : ℤ) : ℝ) := by push_cast; ring

/-- Beukers' irrationality criterion: if `f₀` and `f i` (`i : Fin k`) are real power series
whose `n`-th coefficients for `n ≥ 1` are rational with denominators dividing
`d ^ n * Nat.lcmUpto n ^ r` (stated for `k r : ℕ`, generalizing `k, r ≥ 1`), and
`f₀ + ∑ i, PowerSeries.C (θ i) * f i` has infinitely many nonzero coefficients and radius of
convergence strictly greater than `d * Real.exp r`, then at least one `θ i` is irrational. -/
theorem beukers_irrationality_criterion {k : ℕ} (f₀ : PowerSeries ℝ)
    (f : Fin k → PowerSeries ℝ) {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (hf₀ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₀.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (hf : ∀ i : Fin k, ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, (f i).coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (θ : Fin k → ℝ)
    (hinf : {n : ℕ | (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).coeff n ≠ 0}.Infinite)
    (hrho :
      ENNReal.ofReal ((d : ℝ) * Real.exp r) <
        (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).radius) :
    ∃ i : Fin k, Irrational (θ i) := by
  by_contra hrat
  push Not at hrat
  choose p hp using fun i ↦ exists_rat_of_not_irrational (hrat i)
  obtain ⟨D, hD_pos, hD_mul⟩ := exists_common_den p
  have hθ_int : ∀ i : Fin k, ∃ z : ℤ, (D : ℝ) * θ i = (z : ℝ) := by
    intro i; rw [hp i]; exact hD_mul i
  set S : PowerSeries ℝ := f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i
  set a : ℝ := (d : ℝ) * Real.exp (r : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have ha_pos : 0 < a := mul_pos hd_pos (Real.exp_pos _)
  obtain ⟨R₀, haR₀, hR₀S⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrho
  set R : ℝ := (R₀ : ℝ)
  have ha_lt_R : a < R := by
    rw [← ENNReal.ofReal_coe_nnreal] at haR₀
    by_contra hle
    push Not at hle
    exact (ENNReal.ofReal_le_ofReal hle).not_gt haR₀
  have hR_pos : 0 < R := ha_pos.trans ha_lt_R
  have hR_norm : ‖R‖ₑ < S.radius := by
    simpa [R, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hR_pos.le,
      ENNReal.ofReal_coe_nnreal] using hR₀S
  have hS_restr : S.IsRestricted R := PowerSeries.isRestricted_of_lt_radius hR_norm
  have h_lim : Tendsto (fun n : ℕ ↦ (D : ℝ) * (‖S.coeff n‖ * R ^ n)) atTop (𝓝 0) := by
    have h0 := ((PowerSeries.isRestricted_iff' R S).mp hS_restr).const_mul (D : ℝ)
    simpa only [mul_zero] using h0
  have h_small : ∀ᶠ n : ℕ in atTop, (D : ℝ) * (‖S.coeff n‖ * R ^ n) < 1 :=
    (tendsto_order.mp h_lim).2 1 zero_lt_one
  have h_ratio : 1 < R / a := (one_lt_div ha_pos).mpr ha_lt_R
  have h_log_pos : 0 < Real.log (R / a) := Real.log_pos h_ratio
  set ε : ℝ := Real.log (R / a) / ((r : ℝ) + 1)
  have hε_pos : 0 < ε := div_pos h_log_pos (by positivity)
  have h_base : (d : ℝ) * Real.exp ((1 + ε) * (r : ℝ)) ≤ R := by
    have hr_div : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hεr : ε * (r : ℝ) ≤ Real.log (R / a) := by
      calc
        ε * (r : ℝ) = Real.log (R / a) * ((r : ℝ) / ((r : ℝ) + 1)) := by
          simp only [ε]; ring
        _ ≤ Real.log (R / a) * 1 := mul_le_mul_of_nonneg_left hr_div h_log_pos.le
        _ = Real.log (R / a) := mul_one _
    calc
      (d : ℝ) * Real.exp ((1 + ε) * (r : ℝ))
          = a * Real.exp (ε * (r : ℝ)) := by
            simp only [a]; rw [add_mul, one_mul, Real.exp_add, mul_assoc]
      _ ≤ a * Real.exp (Real.log (R / a)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hεr) ha_pos.le
      _ = R := by rw [Real.exp_log (zero_lt_one.trans h_ratio)]; field_simp [ha_pos.ne']
  have hev_zero : ∀ᶠ n : ℕ in atTop, S.coeff n = 0 := by
    filter_upwards [h_small, lcmUpto_eventually_le_exp hε_pos, eventually_ge_atTop 1] with
      n hn_small hn_lcm hn1
    have hlcm_pow : (Nat.lcmUpto n : ℝ) ^ r ≤ (Real.exp ((1 + ε) * (r : ℝ))) ^ n := by
      have h1 : (Nat.lcmUpto n : ℝ) ^ r ≤ (Real.exp ((1 + ε) * (n : ℝ))) ^ r :=
        pow_le_pow_left₀ (by positivity) hn_lcm.le r
      calc
        (Nat.lcmUpto n : ℝ) ^ r ≤ (Real.exp ((1 + ε) * (n : ℝ))) ^ r := h1
        _ = Real.exp ((r : ℝ) * ((1 + ε) * (n : ℝ))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp ((n : ℝ) * ((1 + ε) * (r : ℝ))) := by ring_nf
        _ = (Real.exp ((1 + ε) * (r : ℝ))) ^ n := Real.exp_nat_mul _ n
    have hM_le_R : (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r ≤ R ^ n := by
      calc
        (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r
            ≤ (d : ℝ) ^ n * (Real.exp ((1 + ε) * (r : ℝ))) ^ n :=
              mul_le_mul_of_nonneg_left hlcm_pow (by positivity)
        _ = ((d : ℝ) * Real.exp ((1 + ε) * (r : ℝ))) ^ n := (mul_pow _ _ n).symm
        _ ≤ R ^ n := pow_le_pow_left₀ (by positivity) h_base n
    obtain ⟨m, hm⟩ := coeff_linear_comb_int f₀ f d r D θ hθ_int hf₀ hf hn1
    have hm_abs : |(m : ℝ)| < 1 := by
      calc
        |(m : ℝ)| = |(D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r * S.coeff n| := by
              rw [hm]
        _ = (D : ℝ) * ((d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r) * |S.coeff n| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]; ring
        _ ≤ (D : ℝ) * R ^ n * |S.coeff n| := by
              gcongr
        _ = (D : ℝ) * (‖S.coeff n‖ * R ^ n) := by
              rw [Real.norm_eq_abs]; ring
        _ < 1 := hn_small
    have hm_zero : m = 0 := by
      have hm_lt : -1 < m ∧ m < 1 := abs_lt.mp (by exact_mod_cast hm_abs : |m| < 1)
      omega
    rw [hm_zero, Int.cast_zero] at hm
    have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos n
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hpre_ne : (D : ℝ) * (d : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ r ≠ 0 := by positivity
    exact (mul_eq_zero.mp hm).resolve_left hpre_ne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_zero
  obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt N
  exact hn_mem (hN n hn_gt.le)

/-- Corollary of `beukers_irrationality_criterion` stated with an explicit real radius of
convergence `ρ` satisfying `d * Real.exp r < ρ`. -/
theorem beukers_irrationality_criterion_of_radius_eq {k : ℕ} (f₀ : PowerSeries ℝ)
    (f : Fin k → PowerSeries ℝ) {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (hf₀ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₀.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (hf : ∀ i : Fin k, ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, (f i).coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (θ : Fin k → ℝ)
    (hinf : {n : ℕ | (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).coeff n ≠ 0}.Infinite)
    {ρ : ℝ}
    (hradius : (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).radius = ENNReal.ofReal ρ)
    (hρ : (d : ℝ) * Real.exp r < ρ) :
    ∃ i : Fin k, Irrational (θ i) := by
  have hρ_pos : 0 < ρ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
    exact (mul_pos hd_pos (Real.exp_pos _)).trans hρ
  have hrho :
      ENNReal.ofReal ((d : ℝ) * Real.exp r) <
        (f₀ + ∑ i : Fin k, PowerSeries.C (θ i) * f i).radius := by
    rw [hradius]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ
  exact beukers_irrationality_criterion f₀ f hd r hf₀ hf θ hinf hrho

/-- Specialization of `beukers_irrationality_criterion` to `k = 1` for a single real parameter
`θ`. -/
theorem beukers_irrationality_criterion_one (f₀ f₁ : PowerSeries ℝ) {d : ℕ} (hd : 1 ≤ d)
    (r : ℕ)
    (hf₀ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₀.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (hf₁ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₁.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (θ : ℝ)
    (hinf : {n : ℕ | (f₀ + PowerSeries.C θ * f₁).coeff n ≠ 0}.Infinite)
    (hrho : ENNReal.ofReal ((d : ℝ) * Real.exp r) < (f₀ + PowerSeries.C θ * f₁).radius) :
    Irrational θ := by
  have h := beukers_irrationality_criterion (k := 1) f₀ (fun _ ↦ f₁) hd r hf₀
    (fun _ ↦ hf₁) (fun _ ↦ θ) (by simpa using hinf) (by simpa using hrho)
  exact h.choose_spec

/-- Specialization of `beukers_irrationality_criterion_of_radius_eq` to `k = 1` for a single real
parameter `θ` and explicit real radius `ρ > d * Real.exp r`. -/
theorem beukers_irrationality_criterion_one_of_radius_eq (f₀ f₁ : PowerSeries ℝ)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (hf₀ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₀.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (hf₁ : ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, f₁.coeff n = q ∧ q.den ∣ d ^ n * Nat.lcmUpto n ^ r)
    (θ : ℝ)
    (hinf : {n : ℕ | (f₀ + PowerSeries.C θ * f₁).coeff n ≠ 0}.Infinite)
    {ρ : ℝ}
    (hradius : (f₀ + PowerSeries.C θ * f₁).radius = ENNReal.ofReal ρ)
    (hρ : (d : ℝ) * Real.exp r < ρ) :
    Irrational θ := by
  have h := beukers_irrationality_criterion_of_radius_eq (k := 1) f₀ (fun _ ↦ f₁) hd r hf₀
    (fun _ ↦ hf₁) (fun _ ↦ θ) (by simpa using hinf) (by simpa using hradius) hρ
  exact h.choose_spec

end Papers.arxiv_2607_17123
