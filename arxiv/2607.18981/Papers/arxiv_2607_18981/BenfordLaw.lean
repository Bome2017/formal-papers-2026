module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Benli, Cécile Dartyge, Charlotte
   Dombrowsky, Paul Pollack, Lola Thompson, "On the digits of the sum of proper divisors",
   arXiv:2607.18981, https://arxiv.org/abs/2607.18981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18981.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import PaperLib.NumberTheory.Equidistribution.LogarithmicDensity
public import PaperLib.NumberTheory.Equidistribution.LogarithmicWeyl
public import PaperLib.NumberTheory.Pretentious.LogarithmicBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Benford's Law for $s(n)$ with Respect to Logarithmic Density

Formalization of Section 3 (Proposition 3.1, Theorem 3.2, Proposition 3.3 and its constant-one
erratum counterexample, Theorem 3.5) and Theorem 1.2 of Benli–Dartyge–Dombrowsky–Pollack–Thompson,
*On the digits of the sum of proper divisors* (`arXiv:2607.18981`), proved under standard Lean
axioms:

* Proposition 3.1 (logarithmic Benford's law $\iff$ logarithmic equidistribution of $\log_g a_n$
  mod $1$) is `Real.isLogBenfordSeq_iff_isLogEquidistributedModOne_logb`.
* Theorem 3.2 (Weyl's criterion for logarithmic density) is
  `Real.isLogEquidistributedModOne_iff_tendsto_stdExp_int`.
* Proposition 3.3 (Granville–Soundararajan logarithmic Halász bound) holds up to an absolute
  multiplicative constant `C > 0` via
  `Pretentious.exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq`, while
  `erratum_prop_gs_const_one_counterexample` exhibits the counterexample to literal constant `1`
  at $f \equiv 1$, $x > 1$.
* `thm_slogmean` (Theorem 3.5): for every $\alpha \in \mathbb{R} \setminus \{0\}$,
  $\frac{1}{\log N} \sum_{1 < n \le N} s(n)^{i\alpha} / n \to 0$.
* `thm_benford_logDensity` and `thm_benford_leadingDigits` (Theorem 1.2): for every base
  $g \ge 2$, $s(n)$ satisfies Benford's law with respect to logarithmic density.
-/

public section

namespace Papers.arxiv_2607_18981

open Finset Filter
open scoped Topology

/-! ### 0. Counterexample to the constant-one Halász logarithmic inequality -/

/-- Counterexample showing that the multiplicative constant cannot be taken equal to `1` in the
logarithmic pretentious bound for bounded multiplicative functions: for `f ≡ 1` and every `x > 1`,
the right-hand exponential equals `1`, which is strictly smaller than
`(Real.log x)⁻¹ * ‖∑ n ∈ Icc 1 ⌊x⌋₊, 1 / n‖`. -/
theorem erratum_prop_gs_const_one_counterexample {x : ℝ} (hx : 1 < x) :
    Real.exp (-(1 / 2) * Pretentious.distanceSq (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1) x) <
      (Real.log x)⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ)‖ :=
  Pretentious.lt_log_inv_mul_norm_sum_Icc_div_one hx

/-! ### 1. Elementary analytic and summation helpers -/

private lemma sigma_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ArithmeticFunction.sigma 1 n := by
  have := Nat.sumProperDivisors_add_self hn; omega

private lemma self_le_sigma_one {n : ℕ} (hn : 1 ≤ n) : n ≤ ArithmeticFunction.sigma 1 n := by
  have := Nat.sumProperDivisors_add_self hn; omega

private lemma self_lt_sigma_one {n : ℕ} (hn : 2 ≤ n) : n < ArithmeticFunction.sigma 1 n := by
  have h1 := Nat.sumProperDivisors_pos_of_two_le hn
  have h2 := Nat.sumProperDivisors_add_self (by omega : 1 ≤ n)
  omega

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

private lemma norm_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ‖(x : ℂ) ^ (Complex.I * (α : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

private lemma norm_natCast_cpow_I_mul {n : ℕ} (hn : 0 < n) (α : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (α : ℂ))‖ = 1 := by
  rw [← Complex.ofReal_natCast]
  exact norm_ofReal_cpow_I_mul (by exact_mod_cast hn) α

private lemma re_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ((x : ℂ) ^ (Complex.I * (α : ℂ))).re = Real.cos (α * Real.log x) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  have harg : (Real.log x : ℂ) * (Complex.I * (α : ℂ)) =
      ((α * Real.log x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_le_sum_of_injOn {α β : Type*}
    {s : Finset α} {t : Finset β} {g : α → ℝ} {h : β → ℝ} (f : α → β)
    (hmaps : ∀ a ∈ s, f a ∈ t) (hinj : Set.InjOn f s)
    (hval : ∀ a ∈ s, g a = h (f a)) (hnn : ∀ b ∈ t, 0 ≤ h b) :
    ∑ a ∈ s, g a ≤ ∑ b ∈ t, h b := by
  classical
  have himg : ∑ a ∈ s, g a = ∑ b ∈ s.image f, h b := by
    rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj ha₁ ha₂ heq)]
    exact Finset.sum_congr rfl hval
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    (fun b hb _ ↦ hnn b hb)

private lemma sum_union_le_add_of_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_Icc_two_inv_pow_le {E : ℕ} (hE : 2 ≤ E) (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ^ E ≤ 8 / (2 : ℝ) ^ E := by
  have hle : ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ^ E ≤
      (1 / (2 : ℝ) ^ (E - 2)) * ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hpow : (2 : ℝ) ^ (E - 2) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ (m : ℝ) ^ E := by
      have h1 : (2 : ℝ) ^ (E - 2) ≤ (m : ℝ) ^ (E - 2) :=
        pow_le_pow_left₀ (by norm_num) hm2 (E - 2)
      have h2 : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      calc (2 : ℝ) ^ (E - 2) * ((m : ℝ) * Real.sqrt (m : ℝ))
          ≤ (m : ℝ) ^ (E - 2) * (m : ℝ) ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (m : ℝ) ^ E := by rw [← pow_add, Nat.sub_add_cancel hE]
    have hpos : 0 < (2 : ℝ) ^ (E - 2) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
      positivity
    rw [one_div_mul_one_div ((2 : ℝ) ^ (E - 2)) ((m : ℝ) * Real.sqrt (m : ℝ))]
    exact one_div_le_one_div_of_le hpos hpow
  calc ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ^ E
      ≤ (1 / (2 : ℝ) ^ (E - 2)) * 2 :=
        le_trans hle (mul_le_mul_of_nonneg_left
          (Real.sum_Icc_two_inv_mul_sqrt_le M) (by positivity))
    _ = 8 / (2 : ℝ) ^ E := by
        have hexp : (2 : ℝ) ^ E = (2 : ℝ) ^ (E - 2) * (2 : ℝ) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hE]
        rw [hexp]; ring

private lemma sum_geom_inv_le_div {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((p : ℝ)⁻¹) ^ j ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  rw [geom_sum_eq hlt1.ne]
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hpow_nn : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ M := by positivity
  rw [show (((p : ℝ)⁻¹) ^ M - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - ((p : ℝ)⁻¹) ^ M) / (1 - (p : ℝ)⁻¹) by rw [← neg_div_neg_eq]; ring_nf]
  have hle : (1 - ((p : ℝ)⁻¹) ^ M) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have heq : 1 / (1 - (p : ℝ)⁻¹) = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
  linarith

private lemma sum_Icc_pow_inv_le {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    ∑ e ∈ Finset.Icc a b, ((p : ℝ) ^ e)⁻¹ ≤ 2 / (p : ℝ) ^ a := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hshift : ∑ e ∈ Finset.Icc a b, ((p : ℝ) ^ e)⁻¹ ≤
      ((p : ℝ) ^ a)⁻¹ * ∑ j ∈ Finset.range (b + 1), ((p : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine sum_le_sum_of_injOn (fun e ↦ e - a)
      (fun e he ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp he).2; omega))
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        dsimp only at heq
        have := (Finset.mem_Icc.mp he₁).1; have := (Finset.mem_Icc.mp he₂).1; omega)
      (fun e he ↦ by
        have hexp : (p : ℝ) ^ e = (p : ℝ) ^ a * (p : ℝ) ^ (e - a) := by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp he).1]
        rw [hexp, mul_inv, inv_pow])
      (fun _ _ ↦ by positivity)
  have hp_div : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc ∑ e ∈ Finset.Icc a b, ((p : ℝ) ^ e)⁻¹
      ≤ ((p : ℝ) ^ a)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) :=
        le_trans hshift (mul_le_mul_of_nonneg_left
          (sum_geom_inv_le_div hp (b + 1)) (by positivity))
    _ ≤ ((p : ℝ) ^ a)⁻¹ * 2 := mul_le_mul_of_nonneg_left hp_div (by positivity)
    _ = 2 / (p : ℝ) ^ a := by ring

private lemma eq_of_minFac_factorization_div_eq {n₁ n₂ : ℕ} (hn1 : 2 ≤ n₁) (hn2 : 2 ≤ n₂)
    (h1 : n₁.minFac = n₂.minFac)
    (h2 : n₁.factorization n₁.minFac = n₂.factorization n₂.minFac)
    (h3 : n₁ / specialPrimeDivisor n₁ = n₂ / specialPrimeDivisor n₂) : n₁ = n₂ := by
  have hγ : specialPrimeDivisor n₁ = specialPrimeDivisor n₂ := by
    rw [specialPrimeDivisor_of_two_le hn1, specialPrimeDivisor_of_two_le hn2, h2, h1]
  calc n₁ = specialPrimeDivisor n₁ * (n₁ / specialPrimeDivisor n₁) :=
        (specialPrimeDivisor_mul_div n₁).symm
    _ = specialPrimeDivisor n₂ * (n₂ / specialPrimeDivisor n₂) := by rw [h3, hγ]
    _ = n₂ := specialPrimeDivisor_mul_div n₂

/-! ### 2. Uniform binomial expansion of $(1 - u)^{i\alpha}$ on $[0, \rho]$ -/

private lemma one_sub_cpow_hasSum_binomial (α : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (Complex.I * (α : ℂ)) k * (-(u : ℂ)) ^ k)
      ((1 - (u : ℂ)) ^ (Complex.I * (α : ℂ))) := by
  have hmem : -(u : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hu0, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu1
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
    (a := Complex.I * (α : ℂ))).hasSum hmem
  have hfun : (fun k : ℕ ↦ binomialSeries ℂ (Complex.I * (α : ℂ)) k fun _ ↦ -(u : ℂ)) =
      fun k : ℕ ↦ Ring.choose (Complex.I * (α : ℂ)) k * (-(u : ℂ)) ^ k := by
    funext k; rw [binomialSeries_apply]; simp
  rw [hfun, zero_add, ← sub_eq_add_neg] at hs
  exact hs

private lemma summable_norm_choose_mul_pow (α : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ ↦ ‖Ring.choose (Complex.I * (α : ℂ)) k‖ * ρ ^ k) := by
  have hmem : (ρ : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (Complex.I * (α : ℂ))).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ0]
    have hlt : ENNReal.ofReal ρ < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hρ1
    exact lt_of_lt_of_le hlt binomialSeries_radius_ge_one
  have hs := (binomialSeries ℂ (Complex.I * (α : ℂ))).summable_norm_apply hmem
  refine hs.congr fun k ↦ ?_
  rw [binomialSeries_apply]
  simp [abs_of_nonneg hρ0]

private lemma exists_binomial_uniform_approx (α : ℝ) {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) :
    ∃ K : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ ρ →
      ‖(1 - (u : ℂ)) ^ (Complex.I * (α : ℂ)) -
        ∑ k ∈ Finset.range K, Ring.choose (Complex.I * (α : ℂ)) k * (-(u : ℂ)) ^ k‖ ≤ ε := by
  have hsum_maj := summable_norm_choose_mul_pow α hρ0 hρ1
  have htend : Tendsto (fun K : ℕ ↦
      ∑' k : ℕ, ‖Ring.choose (Complex.I * (α : ℂ)) (k + K)‖ * ρ ^ (k + K)) atTop (𝓝 0) := by
    have h1 := hsum_maj.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun K : ℕ ↦
        (∑' k : ℕ, ‖Ring.choose (Complex.I * (α : ℂ)) k‖ * ρ ^ k) -
          ∑ k ∈ Finset.range K, ‖Ring.choose (Complex.I * (α : ℂ)) k‖ * ρ ^ k) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := ∑' k : ℕ, ‖Ring.choose (Complex.I * (α : ℂ)) k‖ * ρ ^ k)).sub h1
    refine h2.congr fun K ↦ ?_
    have hsplit := hsum_maj.sum_add_tsum_nat_add K
    linarith
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨K, hK⟩
  refine ⟨K, fun u hu0 huρ ↦ ?_⟩
  have hhs := one_sub_cpow_hasSum_binomial α hu0 (lt_of_le_of_lt huρ hρ1)
  have hdiff : (1 - (u : ℂ)) ^ (Complex.I * (α : ℂ)) -
      ∑ k ∈ Finset.range K, Ring.choose (Complex.I * (α : ℂ)) k * (-(u : ℂ)) ^ k =
      ∑' k : ℕ, Ring.choose (Complex.I * (α : ℂ)) (k + K) * (-(u : ℂ)) ^ (k + K) := by
    have hsplit := hhs.summable.sum_add_tsum_nat_add K
    rw [hhs.tsum_eq] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hshift_maj : Summable (fun k : ℕ ↦
      ‖Ring.choose (Complex.I * (α : ℂ)) (k + K)‖ * ρ ^ (k + K)) :=
    (summable_nat_add_iff K).mpr hsum_maj
  have hterm_le : ∀ k : ℕ, ‖Ring.choose (Complex.I * (α : ℂ)) (k + K) * (-(u : ℂ)) ^ (k + K)‖ ≤
      ‖Ring.choose (Complex.I * (α : ℂ)) (k + K)‖ * ρ ^ (k + K) := fun k ↦ by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huρ _) (norm_nonneg _)
  have hshift_norm : Summable (fun k : ℕ ↦
      ‖Ring.choose (Complex.I * (α : ℂ)) (k + K) * (-(u : ℂ)) ^ (k + K)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hshift_maj
  have hKlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hKlt
  exact le_trans (norm_tsum_le_tsum_norm hshift_norm)
    (le_trans (Summable.tsum_le_tsum hterm_le hshift_norm hshift_maj) hKlt.le)

private lemma sumProperDivisors_cpow_eq_sigma_mul {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) =
      (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
        (1 - ((n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) : ℂ)) ^ (Complex.I * (α : ℂ)) := by
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast sigma_one_pos (by omega)
  have hu_lt : (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) < 1 :=
    (div_lt_one hsig_pos).mpr (by exact_mod_cast self_lt_sigma_one hn)
  have hreal : (Nat.sumProperDivisors n : ℝ) =
      (ArithmeticFunction.sigma 1 n : ℝ) *
        (1 - (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ)) := by
    have hadd : (Nat.sumProperDivisors n : ℝ) + (n : ℝ) = (ArithmeticFunction.sigma 1 n : ℝ) := by
      exact_mod_cast Nat.sumProperDivisors_add_self (by omega : 1 ≤ n)
    have hsub : (Nat.sumProperDivisors n : ℝ) = (ArithmeticFunction.sigma 1 n : ℝ) - (n : ℝ) := by
      linarith
    rw [hsub]; field_simp [hsig_pos.ne']
  have hcomplex : (Nat.sumProperDivisors n : ℂ) =
      ((ArithmeticFunction.sigma 1 n : ℝ) : ℂ) *
        ((1 - (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcomplex, Complex.mul_cpow_ofReal_nonneg hsig_pos.le (by linarith)]
  push_cast; rfl

/-! ### 3. The multiplicative functions $b_p(m)$ and their vanishing logarithmic mean -/

private noncomputable def sigmaTwist (α : ℝ) (p k : ℕ) : ArithmeticFunction ℂ where
  toFun m :=
    if m = 0 then 0
    else if ∀ q ∈ m.primeFactors, p < q then
      (ArithmeticFunction.sigma 1 m : ℂ) ^ (Complex.I * (α : ℂ)) *
        ((m : ℂ) / (ArithmeticFunction.sigma 1 m : ℂ)) ^ k
    else 0
  map_zero' := by simp

private lemma sigmaTwist_apply_of_ne_zero (α : ℝ) (p k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    sigmaTwist α p k m =
      if ∀ q ∈ m.primeFactors, p < q then
        (ArithmeticFunction.sigma 1 m : ℂ) ^ (Complex.I * (α : ℂ)) *
          ((m : ℂ) / (ArithmeticFunction.sigma 1 m : ℂ)) ^ k
      else 0 := by
  change (if m = 0 then 0 else _) = _
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hm)]

private lemma sigmaTwist_isMultiplicative (α : ℝ) (p k : ℕ) :
    (sigmaTwist α p k).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · rw [sigmaTwist_apply_of_ne_zero α p k one_ne_zero]; simp
  · intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    rw [sigmaTwist_apply_of_ne_zero α p k (mul_ne_zero hm hn),
      sigmaTwist_apply_of_ne_zero α p k hm, sigmaTwist_apply_of_ne_zero α p k hn]
    have hiff : (∀ q ∈ (m * n).primeFactors, p < q) ↔
        (∀ q ∈ m.primeFactors, p < q) ∧ (∀ q ∈ n.primeFactors, p < q) := by
      rw [Nat.primeFactors_mul hm hn]; simp [or_imp, forall_and]
    by_cases h1 : ∀ q ∈ m.primeFactors, p < q
    · by_cases h2 : ∀ q ∈ n.primeFactors, p < q
      · have h12 : ∀ q ∈ (m * n).primeFactors, p < q := hiff.mpr ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h12).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
        have hsig_mul : ArithmeticFunction.sigma 1 (m * n) =
            ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
        have hcast_sig : (ArithmeticFunction.sigma 1 (m * n) : ℂ) =
            ((ArithmeticFunction.sigma 1 m : ℝ) : ℂ) *
              ((ArithmeticFunction.sigma 1 n : ℝ) : ℂ) := by exact_mod_cast hsig_mul
        rw [hcast_sig, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
        push_cast; rw [mul_div_mul_comm, mul_pow]; ring
      · have h12 : ¬ ∀ q ∈ (m * n).primeFactors, p < q := fun h ↦ h2 (hiff.mp h).2
        rw [ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), mul_zero]
    · have h12 : ¬ ∀ q ∈ (m * n).primeFactors, p < q := fun h ↦ h1 (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), zero_mul]

private lemma norm_sigmaTwist_le_one (α : ℝ) (p k m : ℕ) :
    ‖sigmaTwist α p k m‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  rw [sigmaTwist_apply_of_ne_zero α p k hm]
  split_ifs
  · have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 m : ℝ) := by
      exact_mod_cast sigma_one_pos (by omega)
    rw [norm_mul, norm_pow, norm_div]
    have h1 : ‖(ArithmeticFunction.sigma 1 m : ℂ) ^ (Complex.I * (α : ℂ))‖ = 1 := by
      simpa using norm_ofReal_cpow_I_mul hsig_pos α
    have h2 : ‖(m : ℂ)‖ / ‖(ArithmeticFunction.sigma 1 m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast, Complex.norm_natCast, div_le_one hsig_pos]
      exact_mod_cast self_le_sigma_one (by omega)
    rw [h1, one_mul]
    exact pow_le_one₀ (by positivity) h2
  · simp

private lemma sigmaTwist_re_prime {α : ℝ} {p k q : ℕ} (hq : q.Prime) (hpq : p < q) :
    (sigmaTwist α p k q).re =
      ((q : ℝ) / ((q : ℝ) + 1)) ^ k * Real.cos (α * Real.log ((q : ℝ) + 1)) := by
  rw [sigmaTwist_apply_of_ne_zero α p k hq.ne_zero]
  have hcond : ∀ r ∈ q.primeFactors, p < r := by
    intro r hr; rw [hq.primeFactors, Finset.mem_singleton] at hr; omega
  have hsig : ArithmeticFunction.sigma 1 q = q + 1 := by
    rw [← pow_one q, ArithmeticFunction.sigma_apply_prime_pow hq,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), hsig]
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hcast : ((q + 1 : ℕ) : ℂ) = (((q : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  have hratio : ((q : ℂ) / (((q : ℝ) + 1 : ℝ) : ℂ)) ^ k =
      ((((q : ℝ) / ((q : ℝ) + 1)) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hratio, mul_comm, Complex.re_ofReal_mul, re_ofReal_cpow_I_mul hq1_pos α]

private lemma abs_re_sigmaTwist_sub_cos_le {α : ℝ} {p k q : ℕ} (hq : q.Prime) (hpq : p < q) :
    |(sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))| ≤
      ((k : ℝ) + |α|) / (q : ℝ) := by
  rw [sigmaTwist_re_prime hq hpq]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hpow : |((q : ℝ) / ((q : ℝ) + 1)) ^ k - 1| ≤ (k : ℝ) / ((q : ℝ) + 1) := by
    have hle1 : ((q : ℝ) / ((q : ℝ) + 1)) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hq1_pos).mpr (by linarith))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hbern : 1 + (k : ℝ) * (-(1 / ((q : ℝ) + 1))) ≤ (1 + (-(1 / ((q : ℝ) + 1)))) ^ k :=
      one_add_mul_le_pow (by have : 1 / ((q : ℝ) + 1) ≤ 1 :=
        (div_le_one hq1_pos).mpr (by linarith); linarith) k
    have heq : 1 + (-(1 / ((q : ℝ) + 1))) = (q : ℝ) / ((q : ℝ) + 1) := by
      field_simp [hq1_pos.ne']; ring
    have hmul : (k : ℝ) * -(1 / ((q : ℝ) + 1)) = -((k : ℝ) / ((q : ℝ) + 1)) := by ring
    rw [heq, hmul] at hbern
    linarith
  have hlog : |Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)| ≤ 1 / (q : ℝ) := by
    rw [← Real.log_div hq1_pos.ne' hq_pos.ne',
      abs_of_nonneg (Real.log_nonneg ((one_le_div hq_pos).mpr (by linarith)))]
    calc Real.log (((q : ℝ) + 1) / (q : ℝ))
        ≤ ((q : ℝ) + 1) / (q : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']; ring
  have hcos : |Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ))| ≤
      |α| / (q : ℝ) := by
    calc |Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ))|
        ≤ |α * Real.log ((q : ℝ) + 1) - α * Real.log (q : ℝ)| := Real.abs_cos_sub_cos_le _ _
      _ = |α| * |Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)| := by rw [← mul_sub, abs_mul]
      _ ≤ |α| * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hlog (abs_nonneg α)
      _ = |α| / (q : ℝ) := by ring
  have htri : ((q : ℝ) / ((q : ℝ) + 1)) ^ k * Real.cos (α * Real.log ((q : ℝ) + 1)) -
      Real.cos (α * Real.log (q : ℝ)) =
      (((q : ℝ) / ((q : ℝ) + 1)) ^ k - 1) * Real.cos (α * Real.log ((q : ℝ) + 1)) +
        (Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ))) := by ring
  rw [htri]
  calc |(((q : ℝ) / ((q : ℝ) + 1)) ^ k - 1) * Real.cos (α * Real.log ((q : ℝ) + 1)) +
        (Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ)))|
      ≤ |((q : ℝ) / ((q : ℝ) + 1)) ^ k - 1| * |Real.cos (α * Real.log ((q : ℝ) + 1))| +
          |Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ))| := by
        simpa [abs_mul] using abs_add_le
          ((((q : ℝ) / ((q : ℝ) + 1)) ^ k - 1) * Real.cos (α * Real.log ((q : ℝ) + 1)))
          (Real.cos (α * Real.log ((q : ℝ) + 1)) - Real.cos (α * Real.log (q : ℝ)))
    _ ≤ ((k : ℝ) / ((q : ℝ) + 1)) * 1 + |α| / (q : ℝ) := by
        gcongr; exact Real.abs_cos_le_one _
    _ ≤ (k : ℝ) / (q : ℝ) + |α| / (q : ℝ) := by rw [mul_one]; gcongr; linarith
    _ = ((k : ℝ) + |α|) / (q : ℝ) := by rw [add_div]

private lemma tendsto_distanceSq_sigmaTwist_atTop {α : ℝ} (hα : α ≠ 0) (p k : ℕ) :
    Tendsto (fun x : ℝ ↦ Pretentious.distanceSq (sigmaTwist α p k) (fun _ ↦ 1) x)
      atTop atTop := by
  obtain ⟨C, _, hC⟩ := Pretentious.exists_abs_distanceSq_one_archTwist_sub_log_le (abs_nonneg α)
  have hcomp : ∀ x : ℝ, 3 ≤ x →
      Real.log (1 + |α| * Real.log x) - (C + 2 * (p : ℝ) + 2 * ((k : ℝ) + |α|)) ≤
        Pretentious.distanceSq (sigmaTwist α p k) (fun _ ↦ 1) x := by
    intro x hx
    have harch_lb : Real.log (1 + |α| * Real.log x) - C ≤
        Pretentious.distanceSq (fun _ ↦ 1) (Pretentious.archTwist α) x := by
      linarith [(abs_le.mp (hC (t := α) le_rfl hx)).1]
    have hdiff : Pretentious.distanceSq (fun _ ↦ 1) (Pretentious.archTwist α) x -
        Pretentious.distanceSq (sigmaTwist α p k) (fun _ ↦ 1) x ≤
        2 * (p : ℝ) + 2 * ((k : ℝ) + |α|) := by
      rw [Pretentious.distanceSq_def, Pretentious.distanceSq_def,
        Pretentious.distanceSqOn_def, Pretentious.distanceSqOn_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ q ∈ Pretentious.primesInRange 0 x,
          (1 - ((1 : ℂ) * starRingEnd ℂ (Pretentious.archTwist α q)).re) / (q : ℝ) -
            (1 - (sigmaTwist α p k q * starRingEnd ℂ 1).re) / (q : ℝ) =
            ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ) := by
        intro q hq
        have hqp : q.Prime := (Pretentious.mem_primesInRange.mp hq).1
        have harch_re : (Pretentious.archTwist α q).re = Real.cos (α * Real.log (q : ℝ)) := by
          rw [Pretentious.archTwist_apply_of_ne_zero α hqp.ne_zero]
          simpa using re_ofReal_cpow_I_mul (by exact_mod_cast hqp.pos : (0 : ℝ) < (q : ℝ)) α
        simp only [one_mul, map_one, mul_one, Complex.conj_re, harch_re]
        ring
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_filter_add_sum_filter_not (Pretentious.primesInRange 0 x) (fun q ↦ q ≤ p)]
      have hle_p : ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ q ≤ p),
          ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ) ≤
          2 * (p : ℝ) := by
        have hsub : (Pretentious.primesInRange 0 x).filter (fun q ↦ q ≤ p) ⊆ Finset.Icc 1 p := by
          intro q hq; rw [Finset.mem_filter, Pretentious.mem_primesInRange] at hq
          exact Finset.mem_Icc.mpr ⟨hq.1.1.one_le, hq.2⟩
        calc ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ q ≤ p),
              ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ)
            ≤ ∑ _q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ q ≤ p), (2 : ℝ) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hqp : q.Prime :=
                (Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp hq).1).1
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
              have hre1 : |(sigmaTwist α p k q).re| ≤ 1 :=
                le_trans (Complex.abs_re_le_norm _) (norm_sigmaTwist_le_one α p k q)
              have hre2 : |Real.cos (α * Real.log (q : ℝ))| ≤ 1 := Real.abs_cos_le_one _
              exact (div_le_iff₀ (by positivity)).mpr
                (by linarith [(abs_le.mp hre1).2, (abs_le.mp hre2).1])
          _ = (((Pretentious.primesInRange 0 x).filter (fun q ↦ q ≤ p)).card : ℝ) * 2 := by simp
          _ ≤ ((Finset.Icc 1 p).card : ℝ) * 2 := by gcongr
          _ = 2 * (p : ℝ) := by rw [Nat.card_Icc]; simp [mul_comm]
      have hgt_p : ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ ¬ q ≤ p),
          ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ) ≤
          2 * ((k : ℝ) + |α|) := by
        have hsub : (Pretentious.primesInRange 0 x).filter (fun q ↦ ¬ q ≤ p) ⊆
            Finset.Icc 2 ⌊x⌋₊ := by
          intro q hq; rw [Finset.mem_filter, Pretentious.mem_primesInRange] at hq
          exact Finset.mem_Icc.mpr ⟨hq.1.1.two_le, Nat.le_floor hq.1.2.2⟩
        calc ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ ¬ q ≤ p),
              ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ)
            ≤ ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ ¬ q ≤ p),
                ((k : ℝ) + |α|) * (1 / (q : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [Finset.mem_filter, Pretentious.mem_primesInRange] at hq
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1.1.pos
              have habs := abs_re_sigmaTwist_sub_cos_le (α := α) (k := k)
                hq.1.1 (Nat.lt_of_not_ge hq.2)
              calc ((sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))) / (q : ℝ)
                  ≤ |(sigmaTwist α p k q).re - Real.cos (α * Real.log (q : ℝ))| / (q : ℝ) :=
                    div_le_div_of_nonneg_right (le_abs_self _) hq_pos.le
                _ ≤ (((k : ℝ) + |α|) / (q : ℝ)) / (q : ℝ) :=
                    div_le_div_of_nonneg_right habs hq_pos.le
                _ = ((k : ℝ) + |α|) * (1 / (q : ℝ) ^ 2) := by ring
          _ = ((k : ℝ) + |α|) *
                ∑ q ∈ (Pretentious.primesInRange 0 x).filter (fun q ↦ ¬ q ≤ p),
                  (1 : ℝ) / (q : ℝ) ^ 2 := by rw [← Finset.mul_sum]
          _ ≤ ((k : ℝ) + |α|) * ∑ m ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) / (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
                (by positivity)
          _ ≤ ((k : ℝ) + |α|) * (8 / (2 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_Icc_two_inv_pow_le le_rfl ⌊x⌋₊) (by positivity)
          _ = 2 * ((k : ℝ) + |α|) := by ring
      linarith
    linarith
  have hlog_atTop : Tendsto (fun x : ℝ ↦
      Real.log (1 + |α| * Real.log x) - (C + 2 * (p : ℝ) + 2 * ((k : ℝ) + |α|))) atTop atTop :=
    Tendsto.atTop_add (Real.tendsto_log_atTop.comp
      (tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.const_mul_atTop (abs_pos.mpr hα))))
      tendsto_const_nhds
  exact tendsto_atTop_mono' atTop ((Filter.eventually_ge_atTop (3 : ℝ)).mono hcomp) hlog_atTop

private lemma tendsto_log_inv_sum_sigmaTwist_div {α : ℝ} (hα : α ≠ 0) (p k d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦
      (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.Icc 1 (N / d), sigmaTwist α p k m / (m : ℂ)) atTop (𝓝 0) := by
  have hmain := Pretentious.tendsto_log_inv_mul_sum_Icc_div_zero
    (sigmaTwist_isMultiplicative α p k) (norm_sigmaTwist_le_one α p k)
    (tendsto_distanceSq_sigmaTwist_atTop hα p k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcomp := hmain.comp (tendsto_natCast_atTop_atTop.atTop_div_const hd_pos)
  have hratio : Tendsto (fun N : ℕ ↦
      ((Real.log ((N : ℝ) / (d : ℝ)) / Real.log (N : ℝ) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hreal : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / (d : ℝ)) / Real.log (N : ℝ))
        atTop (𝓝 1) := by
      have hsub : Tendsto (fun N : ℕ ↦ 1 - Real.log (d : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlogN : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      rw [Real.log_div hN_pos.ne' hd_pos.ne', sub_div, div_self hlogN]
    exact (Complex.continuous_ofReal.tendsto 1).comp hreal
  have hprod := hratio.mul hcomp
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * d)] with N hN
  have hfloor : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨(le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d),
      (div_lt_iff₀ hd_pos).mpr ?_⟩
    have hlt : N < (N / d + 1) * d := by
      have := Nat.div_add_mod N d; have := Nat.mod_lt N (by omega : 0 < d); nlinarith
    exact_mod_cast hlt
  have hgt1 : (1 : ℝ) < (N : ℝ) / (d : ℝ) := by
    rw [one_lt_div hd_pos]; exact_mod_cast (by omega : d < N)
  have hlog_ne : (Real.log ((N : ℝ) / (d : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hgt1).ne'
  dsimp only [Function.comp_def]
  rw [hfloor, Complex.ofReal_div]
  field_simp [hlog_ne]

/-! ### 4. Bounding the small-special-prime-divisor subsum $T_1(N)$ -/

private lemma specialPrimeDivisor_mem_primePowers {n B : ℕ} (hn : 2 ≤ n)
    (hγ : specialPrimeDivisor n ≤ B) :
    specialPrimeDivisor n ∈ (Finset.Icc 2 B).filter IsPrimePow := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hfac : 1 ≤ n.factorization n.minFac :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  rw [Finset.mem_filter, Finset.mem_Icc, specialPrimeDivisor_of_two_le hn]
  refine ⟨⟨?_, by rw [← specialPrimeDivisor_of_two_le hn]; exact hγ⟩,
    hp.isPrimePow.pow (by omega)⟩
  calc 2 ≤ n.minFac := hp.two_le
    _ = n.minFac ^ 1 := (pow_one _).symm
    _ ≤ n.minFac ^ n.factorization n.minFac := Nat.pow_le_pow_right hp.pos hfac

private lemma sum_fiber_specialPrimeDivisor_eq {α : ℝ} {p e k N : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) :
    ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n = p ^ e),
      (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
        (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k / (n : ℂ) =
      ((ArithmeticFunction.sigma 1 (p ^ e) : ℂ) ^ (Complex.I * (α : ℂ)) *
        (-((p ^ e : ℂ) / (ArithmeticFunction.sigma 1 (p ^ e) : ℂ))) ^ k / (p ^ e : ℂ)) *
        ∑ m ∈ Finset.Icc 1 (N / p ^ e), sigmaTwist α p k m / (m : ℂ) := by
  have hpe2 : 2 ≤ p ^ e :=
    le_trans hp.two_le (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos he)
  have hpe_pos : 0 < p ^ e := by omega
  have hsum_filter :
      ∑ m ∈ Finset.Icc 1 (N / p ^ e), sigmaTwist α p k m / (m : ℂ) =
        ∑ m ∈ (Finset.Icc 1 (N / p ^ e)).filter (fun m ↦ ∀ q ∈ m.primeFactors, p < q),
          sigmaTwist α p k m / (m : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / p ^ e))
      (fun m ↦ ∀ q ∈ m.primeFactors, p < q)]
    have hzero : ∑ m ∈ (Finset.Icc 1 (N / p ^ e)).filter (fun m ↦ ¬ ∀ q ∈ m.primeFactors, p < q),
        sigmaTwist α p k m / (m : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [sigmaTwist_apply_of_ne_zero α p k (by omega),
        ite_eq_right_iff.mpr (fun h ↦ (hm.2 h).elim), zero_div]
    rw [hzero, add_zero]
  rw [hsum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ ↦ p ^ e * m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hmul_ge : 2 ≤ p ^ e * m := by nlinarith
    have hmul_le : p ^ e * m ≤ N :=
      le_trans (Nat.mul_le_mul_left (p ^ e) hm.1.2) (Nat.mul_div_le N (p ^ e))
    exact ⟨⟨hmul_ge, hmul_le⟩,
      (specialPrimeDivisor_eq_iff hmul_ge hp he).mpr ⟨m, hm.1.1, rfl, hm.2⟩⟩
  · intro m₁ _ m₂ _ heq; exact mul_left_cancel₀ hpe_pos.ne' heq
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (specialPrimeDivisor_eq_iff hn.1.1 hp he).mp hn.2 with ⟨m, hm1, rfl, hq_gt⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hm1, (Nat.le_div_iff_mul_le hpe_pos).mpr (by rw [mul_comm]; exact hn.1.2)⟩, hq_gt⟩, rfl⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hp_ndvd : ¬ p ∣ m := fun hd ↦
      lt_irrefl p (hm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
    have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left e
    have hsig_mul : ArithmeticFunction.sigma 1 (p ^ e * m) =
        ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 m :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    have hcast_sig : (ArithmeticFunction.sigma 1 (p ^ e * m) : ℂ) =
        ((ArithmeticFunction.sigma 1 (p ^ e) : ℝ) : ℂ) *
          ((ArithmeticFunction.sigma 1 m : ℝ) : ℂ) := by exact_mod_cast hsig_mul
    rw [sigmaTwist_apply_of_ne_zero α p k (by omega),
      ite_eq_left_iff.mpr (fun h ↦ (h hm.2).elim), hcast_sig,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast
    have hneg_pow : (-(((p : ℂ) ^ e * (m : ℂ)) /
        ((ArithmeticFunction.sigma 1 (p ^ e) : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ)))) ^ k =
        (-((p : ℂ) ^ e / (ArithmeticFunction.sigma 1 (p ^ e) : ℂ))) ^ k *
          ((m : ℂ) / (ArithmeticFunction.sigma 1 m : ℂ)) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg_pow]; ring

private lemma eventually_norm_T1_le {α : ℝ} (hα : α ≠ 0) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B),
          (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ)‖ ≤
        3 / (B : ℝ) := by
  set P : Finset ℕ := (Finset.Icc 2 B).filter IsPrimePow
  have h2P : 2 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hB⟩, Nat.prime_two.isPrimePow⟩
  have hP_ne : P.Nonempty := ⟨2, h2P⟩
  let ratio : ℕ → ℝ := fun q ↦ (q : ℝ) / (ArithmeticFunction.sigma 1 q : ℝ)
  set ρ : ℝ := P.sup' hP_ne ratio
  have hρ0 : 0 ≤ ρ := le_trans (by positivity : (0 : ℝ) ≤ ratio 2) (Finset.le_sup' ratio h2P)
  have hρ1 : ρ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro q hq
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 q : ℝ) := by
      exact_mod_cast sigma_one_pos (by omega)
    exact (div_lt_one hsig_pos).mpr (by exact_mod_cast self_lt_sigma_one hq2)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  obtain ⟨K, hK⟩ := exists_binomial_uniform_approx α hρ0 hρ1 (one_div_pos.mpr hB_pos)
  let mainTerm : ℕ → ℂ := fun N ↦
    (Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B),
        (∑ k ∈ Finset.range K,
          Ring.choose (Complex.I * (α : ℂ)) k *
            (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
              (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ)
  have hmain_tendsto : Tendsto mainTerm atTop (𝓝 0) := by
    have hrewrite : ∀ N : ℕ, mainTerm N =
        ∑ k ∈ Finset.range K, Ring.choose (Complex.I * (α : ℂ)) k *
          ∑ q ∈ P, (Real.log (N : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n = q),
              (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k / (n : ℂ) := by
      intro N
      dsimp only [mainTerm]
      have hswap : ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B),
          (∑ k ∈ Finset.range K,
            Ring.choose (Complex.I * (α : ℂ)) k *
              (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ) =
          ∑ k ∈ Finset.range K, Ring.choose (Complex.I * (α : ℂ)) k *
            ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B),
              (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k / (n : ℂ) := by
        simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B)) (t := P)
        (g := specialPrimeDivisor)
        (fun n hn ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          exact specialPrimeDivisor_mem_primePowers hn.1.1 hn.2)
        (fun n ↦ (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
          (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k / (n : ℂ))).symm
      rw [hfib, ← mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hqB : q ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      exact ⟨fun ⟨⟨hn, _⟩, hγ⟩ ↦ ⟨hn, hγ⟩, fun ⟨hn, hγ⟩ ↦ ⟨⟨hn, hγ ▸ hqB⟩, hγ⟩⟩
    refine Tendsto.congr (fun N ↦ (hrewrite N).symm) ?_
    refine tendsto_finset_sum_zero (Finset.range K) _ fun k _ ↦ ?_
    have hinner : Tendsto (fun N : ℕ ↦ ∑ q ∈ P, (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n = q),
          (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
            (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k / (n : ℂ)) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero P _ fun q hq ↦ ?_
      rcases (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2 with ⟨p, e, hp, he, rfl⟩
      have hconst := (tendsto_log_inv_sum_sigmaTwist_div hα p k (p ^ e)
        (Nat.one_le_pow e p hp.pos)).const_mul
        ((ArithmeticFunction.sigma 1 (p ^ e) : ℂ) ^ (Complex.I * (α : ℂ)) *
          (-((p ^ e : ℂ) / (ArithmeticFunction.sigma 1 (p ^ e) : ℂ))) ^ k / (p ^ e : ℂ))
      rw [mul_zero] at hconst
      refine hconst.congr fun N ↦ ?_
      rw [sum_fiber_specialPrimeDivisor_eq hp he]; ring
    simpa using hinner.const_mul (Ring.choose (Complex.I * (α : ℂ)) k)
  have hmain_ev : ∀ᶠ N : ℕ in atTop, ‖mainTerm N‖ < 1 / (B : ℝ) := by
    rcases (Metric.tendsto_atTop.mp hmain_tendsto) (1 / (B : ℝ)) (one_div_pos.mpr hB_pos)
      with ⟨N₀, hN₀⟩
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    simpa [dist_zero_right] using hN₀ N hN
  filter_upwards [Filter.eventually_ge_atTop 3, hmain_ev] with N hN3 hNmain
  set S := (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B)
  have hsplit : (Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ S, (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ) =
      mainTerm N + (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ S, ((Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) -
          ∑ k ∈ Finset.range K,
            Ring.choose (Complex.I * (α : ℂ)) k *
              (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ) := by
    dsimp only [mainTerm, S]; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsplit]
  have hlogN : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by exact_mod_cast hN3)
  have htail : ‖(Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ S, ((Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) -
        ∑ k ∈ Finset.range K,
          Ring.choose (Complex.I * (α : ℂ)) k *
            (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
              (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ)‖ ≤
      2 / (B : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hsum_le : ‖∑ n ∈ S, ((Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) -
        ∑ k ∈ Finset.range K,
          Ring.choose (Complex.I * (α : ℂ)) k *
            (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
              (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ)‖ ≤
        (1 / (B : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
      calc ‖∑ n ∈ S, _‖
          ≤ ∑ n ∈ S, ‖((Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) -
              ∑ k ∈ Finset.range K,
                Ring.choose (Complex.I * (α : ℂ)) k *
                  (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                    (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k) / (n : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ S, (1 / (B : ℝ)) * (n : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hγB : specialPrimeDivisor n ≤ B := (Finset.mem_filter.mp hn).2
            rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            set u : ℝ := (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ)
            have huρ : u ≤ ρ := le_trans (self_div_sigma_le_of_specialPrimeDivisor (by omega))
              (Finset.le_sup' ratio (specialPrimeDivisor_mem_primePowers hn2 hγB))
            have hfactor : (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) -
                ∑ k ∈ Finset.range K,
                  Ring.choose (Complex.I * (α : ℂ)) k *
                    (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                      (-((n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ))) ^ k =
                (ArithmeticFunction.sigma 1 n : ℂ) ^ (Complex.I * (α : ℂ)) *
                  ((1 - (u : ℂ)) ^ (Complex.I * (α : ℂ)) -
                    ∑ k ∈ Finset.range K,
                      Ring.choose (Complex.I * (α : ℂ)) k * (-(u : ℂ)) ^ k) := by
              have huC : (u : ℂ) = (n : ℂ) / (ArithmeticFunction.sigma 1 n : ℂ) := by simp [u]
              rw [sumProperDivisors_cpow_eq_sigma_mul hn2 α, mul_sub, Finset.mul_sum, huC]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hfactor, norm_mul, norm_natCast_cpow_I_mul (sigma_one_pos (by omega)) α, one_mul]
            exact hK u (by positivity) huρ
        _ = (1 / (B : ℝ)) * ∑ n ∈ S, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ (1 / (B : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
                exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩) (fun _ _ _ ↦ by positivity))
              (by positivity)
    calc (Real.log (N : ℝ))⁻¹ * ‖∑ n ∈ S, _‖
        ≤ (Real.log (N : ℝ))⁻¹ * ((1 / (B : ℝ)) * (Real.log (N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (le_trans hsum_le (mul_le_mul_of_nonneg_left
              (Nat.sum_Icc_inv_le_log_add_one (by omega)) (by positivity))) (by positivity)
      _ ≤ (Real.log (N : ℝ))⁻¹ * ((1 / (B : ℝ)) * (2 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
      _ = 2 / (B : ℝ) := by field_simp [(by linarith : Real.log (N : ℝ) ≠ 0)]
  calc ‖mainTerm N + _‖
      ≤ ‖mainTerm N‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 1 / (B : ℝ) + 2 / (B : ℝ) := add_le_add hNmain.le htail
    _ = 3 / (B : ℝ) := by ring

/-! ### 5. Finite Euler product and Mertens bound for rough integers -/

private lemma sum_smooth_inv_le_prod_prime_div_sub_one (M : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ m.primeFactors ⊆ P), (m : ℝ)⁻¹ ≤
      ∏ q ∈ P, ((q : ℝ) / ((q : ℝ) - 1)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun m ↦ m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_singleton]
      by_contra hne
      exact Finset.notMem_empty _ (hm.2 (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩))
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
      (by simp)
  | insert p P' hp_not ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not]
    set S_ins := (Finset.Icc 1 M).filter (fun m ↦ m.primeFactors ⊆ insert p P')
    set S' := (Finset.Icc 1 M).filter (fun m ↦ m.primeFactors ⊆ P')
    have hle_prod : ∑ m ∈ S_ins, (m : ℝ)⁻¹ ≤
        ∑ x ∈ Finset.range (M + 1) ×ˢ S', ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn (fun m ↦ (m.factorization p, m / p ^ (m.factorization p)))
        ?_ ?_ ?_ (fun _ _ ↦ by positivity)
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        set j := m.factorization p
        set r := m / p ^ j
        have hmul : p ^ j * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
        have hj_lt : j < M + 1 := by
          have h1 := Nat.lt_two_pow_self (n := j)
          have h2 := Nat.pow_le_pow_left hp.two_le j
          have h3 : p ^ j ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
          omega
        have hr1 : 1 ≤ r := by
          by_contra hr0; push Not at hr0
          rw [Nat.lt_one_iff.mp hr0, mul_zero] at hmul; omega
        refine ⟨hj_lt, ⟨hr1, le_trans (Nat.div_le_self m _) hm.1.2⟩, fun q hq ↦ ?_⟩
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqdvd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqp, hqdvd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p)), by omega⟩
        have hqne : q ≠ p := fun heq ↦ Nat.not_dvd_ordCompl hp (by omega) (heq ▸ hqdvd)
        exact (Finset.mem_insert.mp (hm.2 hqm)).resolve_left hqne
      · intro m₁ _ m₂ _ heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        calc m₁ = p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) :=
              (Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)).symm
          _ = p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) := by rw [h2, h1]
          _ = m₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
      · intro m _
        have hcast : (m : ℝ) = (p : ℝ) ^ (m.factorization p) *
            ((m / p ^ (m.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
        rw [hcast, mul_inv, inv_pow]
    rw [Finset.sum_product] at hle_prod
    dsimp only at hle_prod
    rw [← Finset.sum_mul_sum] at hle_prod
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact le_trans hle_prod (mul_le_mul (sum_geom_inv_le_div hp.two_le (M + 1)) (ih hP')
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))

private lemma exists_rough_mertens_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ w N : ℕ, 2 ≤ w → w ≤ N →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q), (m : ℝ)⁻¹ ≤
        C * (Real.log (N : ℝ) / Real.log (w : ℝ)) := by
  obtain ⟨C₁, hC₁, hM₁⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  obtain ⟨C₂, hC₂, hM₂⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set A₁ : ℝ := Real.exp Real.eulerMascheroniConstant + C₁ / Real.log 2
  set A₂ : ℝ := Real.exp (-Real.eulerMascheroniConstant) + C₂ / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A₁ * A₂, by positivity, fun w N hw hwN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hw hwN)
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have htop : ∏ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      A₁ * Real.log (N : ℝ) := by
    have h := (abs_le.mp (hM₁ (N : ℝ) hN2)).2; rw [Nat.floor_natCast] at h
    have hC := div_le_div_of_nonneg_left hC₁.le hlog2 (Real.log_le_log (by norm_num) hN2)
    exact (div_le_iff₀ hlogN_pos).mp (by linarith)
  have hbot : ∏ q ∈ (Finset.Icc 1 w).filter Nat.Prime, (1 - 1 / (q : ℝ)) ≤
      A₂ / Real.log (w : ℝ) := by
    have h := (abs_le.mp (hM₂ (w : ℝ) hw2)).2; rw [Nat.floor_natCast] at h
    have hC := div_le_div_of_nonneg_left hC₂.le hlog2 (Real.log_le_log (by norm_num) hw2)
    exact (le_div_iff₀ hlogw_pos).mpr (by linarith)
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      (Finset.Icc 1 w).filter Nat.Prime ∪
        (Finset.Icc 1 N).filter (fun q ↦ q.Prime ∧ w < q) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hqw : q ≤ w
    · exact ⟨fun h ↦ Or.inl ⟨⟨h.1.1, hqw⟩, h.2⟩,
        fun h ↦ h.elim (fun h ↦ ⟨⟨h.1.1, le_trans h.1.2 hwN⟩, h.2⟩) (fun h ↦ ⟨h.1, h.2.1⟩)⟩
    · exact ⟨fun h ↦ Or.inr ⟨h.1, h.2, by omega⟩,
        fun h ↦ h.elim (fun h ↦ absurd h.1.2 hqw) (fun h ↦ ⟨h.1, h.2.1⟩)⟩
  have hdisj : Disjoint ((Finset.Icc 1 w).filter Nat.Prime)
      ((Finset.Icc 1 N).filter (fun q ↦ q.Prime ∧ w < q)) :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  have hprod_eq : ∏ q ∈ (Finset.Icc 1 N).filter (fun q ↦ q.Prime ∧ w < q),
      ((q : ℝ) / ((q : ℝ) - 1)) =
      (∏ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))) *
        (∏ q ∈ (Finset.Icc 1 w).filter Nat.Prime, (1 - 1 / (q : ℝ))) := by
    rw [hsplit, Finset.prod_union hdisj, mul_right_comm, ← Finset.prod_mul_distrib]
    have hcancel : ∏ q ∈ (Finset.Icc 1 w).filter Nat.Prime,
        ((q : ℝ) / ((q : ℝ) - 1) * (1 - 1 / (q : ℝ))) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.one_lt
      field_simp [hq_pos.ne', (by linarith : (q : ℝ) - 1 ≠ 0)]
    rw [hcancel, one_mul]
  have hbot_nn : 0 ≤ ∏ q ∈ (Finset.Icc 1 w).filter Nat.Prime, (1 - 1 / (q : ℝ)) :=
    Finset.prod_nonneg fun q hq ↦ by
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hqp.pos)).mpr
        (by exact_mod_cast hqp.one_le)
      linarith
  set P := (Finset.Icc 1 N).filter (fun q ↦ q.Prime ∧ w < q)
  have hrough_le :
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q), (m : ℝ)⁻¹ ≤
      ∏ q ∈ P, ((q : ℝ) / ((q : ℝ) - 1)) := by
    have hsub : (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q) ⊆
        (Finset.Icc 1 N).filter (fun m ↦ m.primeFactors ⊆ P) := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨hm.1, fun q hq ↦ ?_⟩
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ N :=
        le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)) hm.1.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, hqle⟩, hqp, hm.2 q hq⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
      (sum_smooth_inv_le_prod_prime_div_sub_one N P fun q hq ↦ (Finset.mem_filter.mp hq).2.1)
  calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q), (m : ℝ)⁻¹
      ≤ (∏ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))) *
          (∏ q ∈ (Finset.Icc 1 w).filter Nat.Prime, (1 - 1 / (q : ℝ))) :=
        hprod_eq ▸ hrough_le
    _ ≤ (A₁ * Real.log (N : ℝ)) * (A₂ / Real.log (w : ℝ)) :=
        mul_le_mul htop hbot hbot_nn (by positivity)
    _ = (A₁ * A₂) * (Real.log (N : ℝ) / Real.log (w : ℝ)) := by ring

/-! ### 6. Bounding the large-special-prime-divisor subsum $T_2(N)$ -/

private lemma sum_S2_bound {B N E : ℕ} (hB : 3 ≤ B) (hBN : B ≤ N) (hE : 2 ≤ E) :
    (Real.log (N : ℝ))⁻¹ *
      ∑ n ∈ (Finset.Icc 2 N).filter
        (fun n ↦ n.minFac ≤ B ∧ E ≤ n.factorization n.minFac), (n : ℝ)⁻¹ ≤
      32 / (2 : ℝ) ^ E := by
  have hlogN : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by exact_mod_cast le_trans hB hBN)
  set A₂ := (Finset.Icc 2 N).filter (fun n ↦ n.minFac ≤ B ∧ E ≤ n.factorization n.minFac)
  set T := (((Finset.Icc 2 B).filter Nat.Prime) ×ˢ Finset.Icc E N) ×ˢ Finset.Icc 1 N
  have hle_T : ∑ n ∈ A₂, (n : ℝ)⁻¹ ≤
      ∑ x ∈ T, ((x.1.1 : ℝ) ^ x.1.2)⁻¹ * (x.2 : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn
      (fun n ↦ ((n.minFac, n.factorization n.minFac), n / specialPrimeDivisor n))
      ?_ ?_ ?_ (fun _ _ ↦ by positivity)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn2, hnN⟩, hpB, heE⟩
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have heN : n.factorization n.minFac ≤ N := by
        have := Nat.lt_two_pow_self (n := n.factorization n.minFac)
        have := Nat.pow_le_pow_left hp.two_le (n.factorization n.minFac)
        have := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n n.minFac); omega
      have hm1 : 1 ≤ n / specialPrimeDivisor n := by
        have hmul := specialPrimeDivisor_mul_div n
        by_contra h0; push Not at h0
        rw [Nat.lt_one_iff.mp h0, mul_zero] at hmul; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpB⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨heE, heN⟩⟩,
        Finset.mem_Icc.mpr ⟨hm1, le_trans (Nat.div_le_self n _) hnN⟩⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      exact eq_of_minFac_factorization_div_eq
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
        (congrArg (fun x ↦ x.1.1) heq) (congrArg (fun x ↦ x.1.2) heq) (congrArg Prod.snd heq)
    · intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hmul : n.minFac ^ (n.factorization n.minFac) * (n / specialPrimeDivisor n) = n := by
        rw [← specialPrimeDivisor_of_two_le hn2, specialPrimeDivisor_mul_div]
      have hcast : (n : ℝ) = ((n.minFac : ℝ) ^ (n.factorization n.minFac)) *
          ((n / specialPrimeDivisor n : ℕ) : ℝ) := by exact_mod_cast hmul.symm
      rw [hcast, mul_inv]
  have hT_eq : ∑ x ∈ T, ((x.1.1 : ℝ) ^ x.1.2)⁻¹ * (x.2 : ℝ)⁻¹ =
      (∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime,
        ∑ e ∈ Finset.Icc E N, ((p : ℝ) ^ e)⁻¹) *
        (∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹) := by
    dsimp only [T]
    rw [Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, Finset.sum_product]
  have hsum_p : ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime,
      ∑ e ∈ Finset.Icc E N, ((p : ℝ) ^ e)⁻¹ ≤ 16 / (2 : ℝ) ^ E := by
    calc ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime, ∑ e ∈ Finset.Icc E N, ((p : ℝ) ^ e)⁻¹
        ≤ ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime, 2 / (p : ℝ) ^ E :=
          Finset.sum_le_sum fun p hp ↦
            sum_Icc_pow_inv_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1 E N
      _ ≤ ∑ p ∈ Finset.Icc 2 B, 2 / (p : ℝ) ^ E :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = 2 * ∑ p ∈ Finset.Icc 2 B, (1 : ℝ) / (p : ℝ) ^ E := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 2 * (8 / (2 : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left (sum_Icc_two_inv_pow_le hE B) (by norm_num)
      _ = 16 / (2 : ℝ) ^ E := by ring
  have hsum_m : ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ 2 * Real.log (N : ℝ) := by
    linarith [Nat.sum_Icc_inv_le_log_add_one (by omega : 1 ≤ N)]
  calc (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₂, (n : ℝ)⁻¹
      ≤ (Real.log (N : ℝ))⁻¹ * ((16 / (2 : ℝ) ^ E) * (2 * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans (hT_eq ▸ hle_T)
          (mul_le_mul hsum_p hsum_m (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)))
          (by positivity)
    _ = 32 / (2 : ℝ) ^ E := by field_simp [(by linarith : Real.log (N : ℝ) ≠ 0)]; ring

private lemma sum_S3_bound {C : ℝ} (hC : 0 < C)
    (hrough : ∀ w N : ℕ, 2 ≤ w → w ≤ N →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q), (m : ℝ)⁻¹ ≤
        C * (Real.log (N : ℝ) / Real.log (w : ℝ)))
    {B N E : ℕ} (hB : 3 ≤ B) (hBN : B ≤ N) :
    (Real.log (N : ℝ))⁻¹ *
      ∑ n ∈ (Finset.Icc 2 N).filter
        (fun n ↦ B < specialPrimeDivisor n ∧ n.minFac ≤ B ∧ n.factorization n.minFac < E),
        (n : ℝ)⁻¹ ≤
      2 * C * (1 / (Real.sqrt (B : ℝ) * Real.log 2) + 2 / Real.log (B : ℝ)) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by exact_mod_cast le_trans hB hBN))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlogB_pos : 0 < Real.log (B : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by exact_mod_cast hB))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A₃ := (Finset.Icc 2 N).filter
    (fun n ↦ B < specialPrimeDivisor n ∧ n.minFac ≤ B ∧ n.factorization n.minFac < E)
  set Pr := (Finset.Icc 2 B).filter Nat.Prime
  have hfib : ∑ n ∈ A₃, (n : ℝ)⁻¹ =
      ∑ p ∈ Pr, ∑ n ∈ A₃.filter (fun n ↦ n.minFac = p), (n : ℝ)⁻¹ :=
    (Finset.sum_fiberwise_of_maps_to (s := A₃) (t := Pr) (g := Nat.minFac) (fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hn.2.2.1⟩, hp⟩)
      (fun n ↦ (n : ℝ)⁻¹)).symm
  have hslice : ∀ p ∈ Pr,
      ∑ n ∈ A₃.filter (fun n ↦ n.minFac = p), (n : ℝ)⁻¹ ≤
        (2 / (B : ℝ)) * (C * (Real.log (N : ℝ) / Real.log (p : ℝ))) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hpB : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
    set E_p := (Finset.range E).filter (fun e ↦ B < p ^ e)
    set R_p := (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, p < q)
    have hinj : ∑ n ∈ A₃.filter (fun n ↦ n.minFac = p), (n : ℝ)⁻¹ ≤
        ∑ x ∈ E_p ×ˢ R_p, ((p : ℝ) ^ x.1)⁻¹ * (x.2 : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn (fun n ↦ (n.factorization p, n / specialPrimeDivisor n))
        ?_ ?_ ?_ (fun _ _ ↦ by positivity)
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn with ⟨⟨⟨hn2, hnN⟩, hγB, _, heE⟩, hmin⟩
        have hm1 : 1 ≤ n / specialPrimeDivisor n := by
          have hmul := specialPrimeDivisor_mul_div n
          by_contra h0; push Not at h0
          rw [Nat.lt_one_iff.mp h0, mul_zero] at hmul; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmin ▸ heE),
          by rw [← hmin, ← specialPrimeDivisor_of_two_le hn2]; exact hγB⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans (Nat.div_le_self n _) hnN⟩,
            fun q hq ↦ hmin ▸ minFac_gt_of_div_specialPrimeDivisor hn2 hq⟩⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have hmin1 : n₁.minFac = p := (Finset.mem_filter.mp hn₁).2
        have hmin2 : n₂.minFac = p := (Finset.mem_filter.mp hn₂).2
        exact eq_of_minFac_factorization_div_eq
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).1).1
          (hmin1.trans hmin2.symm) (by rw [hmin1, hmin2]; exact congrArg Prod.fst heq)
          (congrArg Prod.snd heq)
      · intro n hn
        have hmin : n.minFac = p := (Finset.mem_filter.mp hn).2
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hn).1).1).1
        have hmul : p ^ (n.factorization p) * (n / specialPrimeDivisor n) = n := by
          rw [← hmin, ← specialPrimeDivisor_of_two_le hn2, specialPrimeDivisor_mul_div]
        have hcast : (n : ℝ) = ((p : ℝ) ^ (n.factorization p)) *
            ((n / specialPrimeDivisor n : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hcast, mul_inv]
    rw [Finset.sum_product] at hinj; dsimp only at hinj; rw [← Finset.sum_mul_sum] at hinj
    have hEp_le : ∑ e ∈ E_p, ((p : ℝ) ^ e)⁻¹ ≤ 2 / (B : ℝ) := by
      by_cases hne : E_p.Nonempty
      · set e₀ := E_p.min' hne
        have hB_lt : B < p ^ e₀ := (Finset.mem_filter.mp (Finset.min'_mem E_p hne)).2
        have hsub : E_p ⊆ Finset.Icc e₀ E := fun e he ↦ Finset.mem_Icc.mpr
          ⟨Finset.min'_le E_p e he, (Finset.mem_range.mp (Finset.mem_filter.mp he).1).le⟩
        calc ∑ e ∈ E_p, ((p : ℝ) ^ e)⁻¹
            ≤ ∑ e ∈ Finset.Icc e₀ E, ((p : ℝ) ^ e)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
          _ ≤ 2 / (p : ℝ) ^ e₀ := sum_Icc_pow_inv_le hp.two_le e₀ E
          _ ≤ 2 / (B : ℝ) := div_le_div_of_nonneg_left (by norm_num) hB_pos
              (by exact_mod_cast hB_lt.le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    exact le_trans hinj (mul_le_mul hEp_le (hrough p N hp.two_le (le_trans hpB hBN))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
  have hsum_pr : ∑ p ∈ Pr, (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ)) ≤
      1 / (Real.sqrt (B : ℝ) * Real.log 2) + 2 / Real.log (B : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Pr (fun p ↦ p ≤ Nat.sqrt B)]
    have hsmall : ∑ p ∈ Pr.filter (fun p ↦ p ≤ Nat.sqrt B),
        (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ)) ≤ 1 / (Real.sqrt (B : ℝ) * Real.log 2) := by
      have hsub : Pr.filter (fun p ↦ p ≤ Nat.sqrt B) ⊆ Finset.Icc 1 (Nat.sqrt B) := fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨by omega, hp.2⟩
      have hsqrt_le : (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast Nat.sqrt_le B
      calc ∑ p ∈ Pr.filter (fun p ↦ p ≤ Nat.sqrt B), (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ))
          ≤ ∑ _p ∈ Pr.filter (fun p ↦ p ≤ Nat.sqrt B), (1 : ℝ) / ((B : ℝ) * Real.log 2) :=
            Finset.sum_le_sum fun p hp ↦ one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hp).1).1).1)) hB_pos.le)
        _ ≤ ((Finset.Icc 1 (Nat.sqrt B)).card : ℝ) * (1 / ((B : ℝ) * Real.log 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        _ = (Nat.sqrt B : ℝ) / ((B : ℝ) * Real.log 2) := by
            rw [Nat.card_Icc]; simp [div_eq_mul_inv]
        _ ≤ Real.sqrt (B : ℝ) / ((B : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_right hsqrt_le (by positivity)
        _ = 1 / (Real.sqrt (B : ℝ) * Real.log 2) := by
            have hsq := Real.mul_self_sqrt hB_pos.le
            field_simp [(Real.sqrt_pos.mpr hB_pos).ne', hlog2_pos.ne', hB_pos.ne']; linarith
    have hlarge : ∑ p ∈ Pr.filter (fun p ↦ ¬ p ≤ Nat.sqrt B),
        (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ)) ≤ 2 / Real.log (B : ℝ) := by
      have hsub : Pr.filter (fun p ↦ ¬ p ≤ Nat.sqrt B) ⊆ Finset.Icc 1 B := fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨by omega, hp.1.1.2⟩
      calc ∑ p ∈ Pr.filter (fun p ↦ ¬ p ≤ Nat.sqrt B), (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ))
          ≤ ∑ _p ∈ Pr.filter (fun p ↦ ¬ p ≤ Nat.sqrt B),
              (1 : ℝ) / ((B : ℝ) * ((1 / 2) * Real.log (B : ℝ))) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hgt : Nat.sqrt B < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
            have hsqrt_le : Real.sqrt (B : ℝ) ≤ (p : ℝ) := by
              rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
              rw [sq]; exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_sqrt B)
                (Nat.mul_le_mul hgt hgt)).le
            have hlog_ge : (1 / 2) * Real.log (B : ℝ) ≤ Real.log (p : ℝ) := by
              have h1 := Real.log_le_log (Real.sqrt_pos.mpr hB_pos) hsqrt_le
              rw [Real.log_sqrt hB_pos.le] at h1; linarith
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hlog_ge hB_pos.le)
        _ ≤ ((Finset.Icc 1 B).card : ℝ) * (1 / ((B : ℝ) * ((1 / 2) * Real.log (B : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        _ = 2 / Real.log (B : ℝ) := by
            rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
            field_simp [hB_pos.ne', hlogB_pos.ne']
    linarith
  calc (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₃, (n : ℝ)⁻¹
      ≤ (Real.log (N : ℝ))⁻¹ *
          ∑ p ∈ Pr, (2 / (B : ℝ)) * (C * (Real.log (N : ℝ) / Real.log (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (hfib ▸ Finset.sum_le_sum hslice) (by positivity)
    _ = 2 * C * ∑ p ∈ Pr, (1 : ℝ) / ((B : ℝ) * Real.log (p : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by field_simp [hlogN_pos.ne']
    _ ≤ 2 * C * (1 / (Real.sqrt (B : ℝ) * Real.log 2) + 2 / Real.log (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_pr (by positivity)

private lemma norm_T2_le {C : ℝ} (hC : 0 < C)
    (hrough : ∀ w N : ℕ, 2 ≤ w → w ≤ N →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ ∀ q ∈ m.primeFactors, w < q), (m : ℝ)⁻¹ ≤
        C * (Real.log (N : ℝ) / Real.log (w : ℝ)))
    {α : ℝ} {B N : ℕ} (hB : 3 ≤ B) (hBN : B ≤ N) :
    ‖(Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ ¬ specialPrimeDivisor n ≤ B),
        (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ)‖ ≤
      (5 * C + 32) / Real.log (B : ℝ) + 2 * C / (Real.sqrt (B : ℝ) * Real.log 2) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by exact_mod_cast le_trans hB hBN))
  have hlogB_ge1 : 1 ≤ Real.log (B : ℝ) := one_le_log_of_three_le (by exact_mod_cast hB)
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le zero_lt_one hlogB_ge1
  set S_gt := (Finset.Icc 2 N).filter (fun n ↦ ¬ specialPrimeDivisor n ≤ B)
  have hnorm : ‖(Real.log (N : ℝ) : ℂ)⁻¹ *
      ∑ n ∈ S_gt, (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ)‖ ≤
      (Real.log (N : ℝ))⁻¹ * ∑ n ∈ S_gt, (n : ℝ)⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN_pos]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) ?_) (by positivity)
    exact le_of_eq (Finset.sum_congr rfl fun n hn ↦ by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      rw [norm_div, Complex.norm_natCast]
      have h1 : ‖(Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ))‖ = 1 :=
        norm_natCast_cpow_I_mul (Nat.sumProperDivisors_pos_of_two_le hn2) α
      rw [h1, one_div])
  set E : ℕ := ⌈10 * Real.log (Real.log (B : ℝ))⌉₊ + 2
  have hlogB_le_pow : Real.log (B : ℝ) ≤ (2 : ℝ) ^ E := by
    have hll_nn : 0 ≤ Real.log (Real.log (B : ℝ)) := Real.log_nonneg hlogB_ge1
    have hE_ge : 10 * Real.log (Real.log (B : ℝ)) ≤ (E : ℝ) := by
      have hceil := Nat.le_ceil (10 * Real.log (Real.log (B : ℝ)))
      have hcast : (E : ℝ) = (⌈10 * Real.log (Real.log (B : ℝ))⌉₊ : ℝ) + 2 := by simp [E]
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc Real.log (B : ℝ)
        = Real.exp (Real.log (Real.log (B : ℝ))) := (Real.exp_log hlogB_pos).symm
      _ ≤ Real.exp ((E : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (2 : ℝ) ^ E := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  set A₁ := (Finset.Icc 1 N).filter (fun n ↦ ∀ q ∈ n.primeFactors, B < q)
  set A₂ := (Finset.Icc 2 N).filter (fun n ↦ n.minFac ≤ B ∧ E ≤ n.factorization n.minFac)
  set A₃ := (Finset.Icc 2 N).filter
    (fun n ↦ B < specialPrimeDivisor n ∧ n.minFac ≤ B ∧ n.factorization n.minFac < E)
  have hcover : S_gt ⊆ A₁ ∪ (A₂ ∪ A₃) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn2, hnN⟩, hγB⟩
    by_cases hmin : B < n.minFac
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩,
        fun q hq ↦ ?_⟩)
      have hle := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.dvd_of_mem_primeFactors hq)
      omega
    · refine Finset.mem_union_right _ ?_
      by_cases he : E ≤ n.factorization n.minFac
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hn2, hnN⟩, Nat.le_of_not_lt hmin, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hn2, hnN⟩, Nat.lt_of_not_ge hγB, Nat.le_of_not_lt hmin,
            Nat.lt_of_not_ge he⟩)
  have hsum_split : ∑ n ∈ S_gt, (n : ℝ)⁻¹ ≤
      (∑ n ∈ A₁, (n : ℝ)⁻¹) + (∑ n ∈ A₂, (n : ℝ)⁻¹) + (∑ n ∈ A₃, (n : ℝ)⁻¹) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ (n : ℝ)⁻¹) hcover
      (fun _ _ _ ↦ by positivity)
    have h2 := sum_union_le_add_of_nonneg (s := A₁) (t := A₂ ∪ A₃)
      (f := fun n ↦ (n : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    have h3 := sum_union_le_add_of_nonneg (s := A₂) (t := A₃)
      (f := fun n ↦ (n : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    linarith
  have hS₁ : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₁, (n : ℝ)⁻¹ ≤ C / Real.log (B : ℝ) := by
    calc (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₁, (n : ℝ)⁻¹
        ≤ (Real.log (N : ℝ))⁻¹ * (C * (Real.log (N : ℝ) / Real.log (B : ℝ))) :=
          mul_le_mul_of_nonneg_left (hrough B N (by omega) hBN) (by positivity)
      _ = C / Real.log (B : ℝ) := by field_simp [hlogN_pos.ne']
  have hS₂ : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₂, (n : ℝ)⁻¹ ≤ 32 / Real.log (B : ℝ) :=
    le_trans (sum_S2_bound hB hBN (by omega : 2 ≤ E))
      (div_le_div_of_nonneg_left (by norm_num) hlogB_pos hlogB_le_pow)
  have hS₃ : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₃, (n : ℝ)⁻¹ ≤
      2 * C * (1 / (Real.sqrt (B : ℝ) * Real.log 2) + 2 / Real.log (B : ℝ)) :=
    sum_S3_bound hC hrough (E := E) hB hBN
  have hmul : (Real.log (N : ℝ))⁻¹ * ∑ n ∈ S_gt, (n : ℝ)⁻¹ ≤
      (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₁, (n : ℝ)⁻¹ +
        (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₂, (n : ℝ)⁻¹ +
        (Real.log (N : ℝ))⁻¹ * ∑ n ∈ A₃, (n : ℝ)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hsum_split
      (by positivity : (0 : ℝ) ≤ (Real.log (N : ℝ))⁻¹)
    linarith
  have hfinal : C / Real.log (B : ℝ) + 32 / Real.log (B : ℝ) +
      2 * C * (1 / (Real.sqrt (B : ℝ) * Real.log 2) + 2 / Real.log (B : ℝ)) =
      (5 * C + 32) / Real.log (B : ℝ) + 2 * C / (Real.sqrt (B : ℝ) * Real.log 2) := by ring
  linarith

/-! ### 7. Main logarithmic mean-value theorem and Benford's law -/

/-- For every nonzero real number `α`, the oscillatory sequence `n ↦ s(n) ^ (I * α)` has
logarithmic mean value `0`. -/
theorem thm_slogmean {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun N : ℕ ↦
      (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 2 N, (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hrough⟩ := exists_rough_mertens_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbound_tendsto : Tendsto (fun B : ℕ ↦
      3 / (B : ℝ) + (5 * C + 32) / Real.log (B : ℝ) +
        2 * C / (Real.sqrt (B : ℝ) * Real.log 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℕ ↦ 3 / (B : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun B : ℕ ↦ (5 * C + 32) / Real.log (B : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun B : ℕ ↦ 2 * C / (Real.sqrt (B : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
          (Real.log_pos (by norm_num)))
    simpa using (h1.add h2).add h3
  rcases (Metric.tendsto_atTop.mp hbound_tendsto) ε hε with ⟨B₀, hB₀⟩
  set B := max 3 B₀
  have hB3 : 3 ≤ B := le_max_left 3 B₀
  have hBε : 3 / (B : ℝ) + (5 * C + 32) / Real.log (B : ℝ) +
      2 * C / (Real.sqrt (B : ℝ) * Real.log 2) < ε := by
    have hval := hB₀ B (le_max_right 3 B₀)
    rw [Real.dist_eq, sub_zero] at hval
    exact lt_of_le_of_lt (le_abs_self _) hval
  have hevN : ∀ᶠ N : ℕ in atTop,
      dist ((Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 2 N, (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ))
        0 < ε := by
    filter_upwards [Filter.eventually_ge_atTop B, eventually_norm_T1_le hα (by omega : 2 ≤ B)]
      with N hBN hN1
    rw [dist_zero_right]
    have hsplit : (Real.log (N : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 2 N, (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ) =
        (Real.log (N : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ specialPrimeDivisor n ≤ B),
            (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ) +
        (Real.log (N : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ ¬ specialPrimeDivisor n ≤ B),
            (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) / (n : ℂ) := by
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hN2 := norm_T2_le hC hrough (α := α) hB3 hBN
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 3 / (B : ℝ) +
            ((5 * C + 32) / Real.log (B : ℝ) + 2 * C / (Real.sqrt (B : ℝ) * Real.log 2)) :=
          add_le_add hN1 hN2
      _ < ε := by linarith
  exact Filter.eventually_atTop.mp hevN

/-- For every integer base `g ≥ 2`, the sum-of-proper-divisors sequence `n ↦ (s(n) : ℝ)` satisfies
Benford's law with respect to logarithmic density. -/
theorem thm_benford_logDensity {g : ℕ} (hg : 2 ≤ g) :
    Real.IsLogBenfordSeq g (fun n ↦ (Nat.sumProperDivisors n : ℝ)) := by
  rw [Real.isLogBenfordSeq_iff_isLogEquidistributedModOne_logb hg,
    Real.isLogEquidistributedModOne_iff_tendsto_stdExp_int]
  intro ℓ hℓ
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  set α : ℝ := 2 * Real.pi * (ℓ : ℝ) / Real.log (g : ℝ)
  have hα : α ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hℓ))
    hlogg_pos.ne'
  have hterm : ∀ n : ℕ, 2 ≤ n →
      CircleMethod.stdExp ((ℓ : ℝ) * Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ)) =
        (Nat.sumProperDivisors n : ℂ) ^ (Complex.I * (α : ℂ)) := by
    intro n hn
    have hs_pos : (0 : ℝ) < (Nat.sumProperDivisors n : ℝ) := by
      exact_mod_cast Nat.sumProperDivisors_pos_of_two_le hn
    have hs_ne : (Nat.sumProperDivisors n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.sumProperDivisors_pos_of_two_le hn).ne'
    rw [CircleMethod.stdExp_def, Complex.cpow_def_of_ne_zero hs_ne, Real.logb]
    have hlogC : Complex.log (Nat.sumProperDivisors n : ℂ) =
        ((Real.log (Nat.sumProperDivisors n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hs_pos.le]
    rw [hlogC]
    congr 1; dsimp only [α]; push_cast; ring
  have h1 : Tendsto (fun N : ℕ ↦
      (Real.log (N : ℝ) : ℂ)⁻¹ *
        CircleMethod.stdExp ((ℓ : ℝ) * Real.logb (g : ℝ) (Nat.sumProperDivisors 1 : ℝ)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun N ↦ by simp only [Function.comp_def, Complex.ofReal_inv]
    simpa only [zero_mul] using hlog.mul_const
      (CircleMethod.stdExp ((ℓ : ℝ) * Real.logb (g : ℝ) (Nat.sumProperDivisors 1 : ℝ)))
  have hsum := h1.add (thm_slogmean hα)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), mul_add]
  congr 1
  · simp
  · congr 1
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hterm n (Finset.mem_Icc.mp hn).1]

/-- For every integer base `g ≥ 2` and positive integer `D ≥ 1`, the set of integers `n > 1` whose
leftmost base-`g` digits of `s(n)` coincide with the base-`g` digits of `D` has logarithmic
density `Real.logb g (1 + 1 / D)`. -/
theorem thm_benford_leadingDigits {g D : ℕ} (hg : 2 ≤ g) (hD : 1 ≤ D) :
    Nat.HasLogarithmicDensity
      {n : ℕ | 1 < n ∧
        (Nat.digits g (Nat.sumProperDivisors n)).reverse.take (Nat.digits g D).length =
          (Nat.digits g D).reverse}
      (Real.logb (g : ℝ) (1 + 1 / (D : ℝ))) := by
  have hben := (Real.isLogBenfordSeq_iff g (fun n ↦ (Nat.sumProperDivisors n : ℝ))).mp
    (thm_benford_logDensity hg) D hD
  set A : Set ℕ :=
    {n : ℕ | 1 < n ∧
      (Nat.digits g (Nat.sumProperDivisors n)).reverse.take (Nat.digits g D).length =
        (Nat.digits g D).reverse}
  set B : Set ℕ :=
    {n : ℕ | (D : ℝ) / (g : ℝ) ^ (Nat.log g D) ≤
        PaperLib.Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ) ∧
      PaperLib.Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ) <
        ((D + 1 : ℕ) : ℝ) / (g : ℝ) ^ (Nat.log g D)}
  have hsymm_sub : symmDiff A B ⊆
      (Set.Iic (max 1 (D ^ 2)) \ {p : ℕ | p.Prime}) ∪ {p : ℕ | p.Prime} := by
    intro n hn
    by_cases hp : n.Prime
    · exact Or.inr hp
    · refine Or.inl ⟨?_, hp⟩
      rw [Set.mem_Iic]
      by_contra hgt; push Not at hgt
      have hn2 : 2 ≤ n := by have := le_max_left 1 (D ^ 2); omega
      have hD2 : D ^ 2 ≤ n := by have := le_max_right 1 (D ^ 2); omega
      have hD_le_s : D ≤ Nat.sumProperDivisors n :=
        le_trans (Nat.le_sqrt.mpr (by simpa [sq] using hD2))
          (Nat.sqrt_le_sumProperDivisors_of_not_prime hn2 hp)
      have hiff : n ∈ A ↔ n ∈ B := by
        have hlead := Nat.leadingDigits_eq_iff_mantissa_mem hg hD hD_le_s
        exact ⟨fun ⟨_, h⟩ ↦ hlead.mp h, fun h ↦ ⟨by omega, hlead.mpr h⟩⟩
      rcases hn with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact hB (hiff.mp hA)
      · exact hA (hiff.mpr hB)
  have hfin_zero : Nat.HasLogarithmicDensity (Set.Iic (max 1 (D ^ 2)) \ {p : ℕ | p.Prime}) 0 :=
    ((Set.finite_Iic (max 1 (D ^ 2))).sdiff).hasLogarithmicDensity_zero
  have hunion_zero :
      Nat.HasLogarithmicDensity
        ((Set.Iic (max 1 (D ^ 2)) \ {p : ℕ | p.Prime}) ∪ {p : ℕ | p.Prime}) 0 := by
    simpa using hfin_zero.union_disjoint Nat.hasLogarithmicDensity_primes_zero
      Set.disjoint_sdiff_left
  exact (Nat.HasLogarithmicDensity.congr_of_symmDiff_zero
    (Nat.hasLogarithmicDensity_zero_of_subset hsymm_sub hunion_zero)).mpr hben

end Papers.arxiv_2607_18981
