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

public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import PaperLib.NumberTheory.SmoothNumbers.Rankin
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Auxiliary Lemmas for Ellipsephic Values of $s(n)$

Formalization of Section 4.1 (Lemmas 4.1–4.3 and the accompanying smooth-bound erratum witness)
of Benli–Dartyge–Dombrowsky–Pollack–Thompson, *On the digits of the sum of proper divisors*
(`arXiv:2607.18981`), proved under standard Lean axioms:

* `lem_smooth_exp_sqrt_log`: upper bound
  $\Psi(x, \exp(\sqrt{\log x})) \ll x \exp(-\sqrt{\log x}/2)$.
* `lem_large_prime_sq_dvd`: upper bound
  $\#\{n \le x : P^+(n) > z,\, P^+(n)^2 \mid n\} \ll x / z$.
* `lem_dvd_sumProperDivisors_range`: upper bound on $\#\{x^\alpha < m \le X : q \mid s(m)\}$ via
  Rankin's method and the Brun–Titchmarsh theorem.
* `erratum_lemma3_smooth_bound_counterexample`: explicit witness for the intermediate smooth-bound
  absorption step in Lemma 4.3.
-/

public section

namespace Papers.arxiv_2607_18981

open Finset

/-! ### 1. Elementary analytic and arithmetic helper lemmas -/

private lemma exp_ge_sq_div_two {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma pow_three_le_exp_mul {u : ℝ} (hu : 1 ≤ u) : u ^ 3 ≤ 6 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [sq_nonneg u]

private lemma add_two_le_exp_quarter {u : ℝ} (hu : 36 ≤ u) : u + 2 ≤ Real.exp (u / 4) := by
  nlinarith [exp_ge_sq_div_two (show 0 ≤ u / 4 by linarith)]

private lemma rpow_neg_three_quarters_le_diff (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * ((m : ℝ) ^ (1 / 4 : ℝ) - ((m - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  set a : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
  set b : ℝ := ((m - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hm_pos _
  have hb_nonneg : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hba : b ≤ a :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le m 1) (by norm_num)
  have ha4 : a ^ 4 = (m : ℝ) := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul hm_pos.le]; norm_num
  have hb4 : b ^ 4 = ((m - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast b 4, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hdiff : a ^ 4 - b ^ 4 = 1 := by rw [ha4, hb4, Nat.cast_sub hm, Nat.cast_one]; ring
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [mul_nonneg hb_nonneg (sub_nonneg.mpr hba)]
  have h1_le : 1 ≤ (a - b) * (4 * a ^ 3) := by
    calc (1 : ℝ) = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by linarith
      _ ≤ (a - b) * (4 * a ^ 3) := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hba)
  have ha3_eq : (m : ℝ) ^ (-(3 / 4 : ℝ)) = (a ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hm_pos.le, ← Real.rpow_neg hm_pos.le]; norm_num
  rw [ha3_eq, inv_le_iff_one_le_mul₀ (pow_pos ha_pos 3)]
  linarith

private lemma sum_primesLE_rpow_neg_three_quarters_le (z : ℝ) (hz : 0 ≤ z) :
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * z ^ (1 / 4 : ℝ) := by
  have hIcc : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := rpow_neg_three_quarters_le_diff (k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hstep
      linarith
  have hsub : Nat.primesLE ⌊z⌋₊ ⊆ Finset.Icc 1 ⌊z⌋₊ := by
    intro p hp; rw [Nat.mem_primesLE] at hp; exact Finset.mem_Icc.mpr ⟨hp.2.pos, hp.1⟩
  calc ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ) ^ (-(3 / 4 : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (m : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ 4 * (⌊z⌋₊ : ℝ) ^ (1 / 4 : ℝ) := hIcc ⌊z⌋₊
    _ ≤ 4 * z ^ (1 / 4 : ℝ) := by gcongr; exact Nat.floor_le hz

private lemma sum_Icc_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ p ∈ Finset.Icc a b, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  have htele : ∀ n, a ≤ n →
      ∑ p ∈ Finset.Icc a n, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hle
      by_cases hka : k + 1 = a
      · subst hka; rw [Finset.Icc_self, Finset.sum_singleton]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        rw [hsub, div_sub_div _ _ hk_pos.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      · have hak : a ≤ k := by omega
        have hI : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hk1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_sub_div _ _ hk_pos.ne' (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith [ih hak]
  by_cases hba : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have := htele b (by omega)
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith

private lemma sum_divisors_inv_mul_totient_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ q₁ ∈ q.divisors, (1 : ℝ) / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) ≤
      (q.divisors.card : ℝ) / (q.totient : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hdiv_tot : ∀ {a : ℕ}, a ∣ q → (a : ℝ) / (a.totient : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) := by
    intro a hdvd
    have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hq0 hdvd
    rw [Nat.div_totient_eq_prod_primeFactors ha, Nat.div_totient_eq_prod_primeFactors hq0,
      ← Finset.prod_sdiff (Nat.primeFactors_mono hdvd hq0)]
    have h1 : 1 ≤ ∏ p ∈ q.primeFactors \ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun _ _ hx hy ↦ one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun p hp ↦ ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt
      rw [one_le_div (by linarith)]; linarith
    have h0 : 0 ≤ ∏ p ∈ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp ↦ by
        have hp1 : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        exact div_nonneg (by linarith) (by linarith)
    exact le_mul_of_one_le_left h0 h1
  have hterm : ∀ q₁ ∈ q.divisors,
      (1 : ℝ) / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) ≤ (1 : ℝ) / (q.totient : ℝ) := by
    intro q₁ hq₁
    have hdvd : q₁ ∣ q := Nat.dvd_of_mem_divisors hq₁
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hq)
    have hq₂_dvd : q / q₁ ∣ q := Nat.div_dvd_of_dvd hdvd
    have hq₂_pos : 0 < q / q₁ := Nat.pos_of_dvd_of_pos hq₂_dvd hq
    have htot₂_pos : (0 : ℝ) < ((q / q₁).totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₂_pos)
    have hmul_eq : (q₁ : ℝ) * ((q / q₁ : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hle := div_le_div_of_nonneg_right (hdiv_tot hq₂_dvd) hq_pos.le
    have h1 : (1 : ℝ) / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) =
        ((q / q₁ : ℕ) : ℝ) / ((q / q₁).totient : ℝ) / (q : ℝ) := by
      rw [← hmul_eq]
      field_simp [hq₁_pos.ne', htot₂_pos.ne', (Nat.cast_pos.mpr hq₂_pos).ne']
    have h2 : (q : ℝ) / (q.totient : ℝ) / (q : ℝ) = 1 / (q.totient : ℝ) := by
      field_simp [hq_pos.ne', htot_pos.ne']
    linarith
  calc ∑ q₁ ∈ q.divisors, (1 : ℝ) / ((q₁ : ℝ) * ((q / q₁).totient : ℝ))
      ≤ ∑ _q₁ ∈ q.divisors, (1 : ℝ) / (q.totient : ℝ) := Finset.sum_le_sum hterm
    _ = (q.divisors.card : ℝ) / (q.totient : ℝ) := by simp [div_eq_mul_inv]

/-! ### 2. Smooth-number bounds (Lemma 4.1 and its $y^2$ variant) -/

/-- Lemma 4.1 of Benli–Dartyge–Dombrowsky–Pollack–Thompson (`arXiv:2607.18981`):
the count of $\exp(\sqrt{\log x})$-smooth integers up to $x$ satisfies
$\Psi(x, \exp(\sqrt{\log x})) \ll x \exp(-\sqrt{\log x} / 2)$. -/
theorem lem_smooth_exp_sqrt_log :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ((Nat.smoothUpToReal x (Real.exp (Real.sqrt (Real.log x)))).card : ℝ) ≤
        C * x * Real.exp (-(Real.sqrt (Real.log x)) / 2) := by
  set M : ℝ := max 36 (Real.exp 5)
  have hM_ge36 : 36 ≤ M := le_max_left _ _
  have hM_exp : Real.exp 5 ≤ M := le_max_right _ _
  refine ⟨6 * Real.exp 30, by positivity, Real.exp (M ^ 2), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog_nonneg : 0 ≤ Real.log x := le_trans (sq_nonneg M) hlog_ge
  set u : ℝ := Real.sqrt (Real.log x)
  have hu_ge_M : M ≤ u := by
    rw [show M = Real.sqrt (M ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hlog_ge
  have hu_ge : (36 : ℝ) ≤ u := le_trans hM_ge36 hu_ge_M
  set z : ℝ := Real.exp u
  have hz_ge3 : 3 ≤ z := by
    have : (3 : ℝ) ≤ u + 1 := by linarith
    exact this.trans (Real.add_one_le_exp u)
  have hzu : z ^ u = x := by
    rw [← Real.exp_mul, Real.mul_self_sqrt hlog_nonneg, Real.exp_log hx_pos]
  have huz : u + 2 ≤ z ^ (1 / 4 : ℝ) := by
    rw [← Real.exp_mul, mul_one_div]
    exact add_two_le_exp_quarter hu_ge
  have hrankin := Nat.card_smoothUpToReal_rpow_le hz_ge3 (by linarith : 0 ≤ u) huz
  rw [hzu, Real.log_exp] at hrankin
  have hlog_u2 : (5 : ℝ) ≤ Real.log (u + 2) := by
    rw [← Real.log_exp 5]
    exact Real.log_le_log (Real.exp_pos 5) (by linarith)
  have hu3_le : u ^ 3 ≤ 6 * Real.exp u := pow_three_le_exp_mul (by linarith)
  have hexp_le : u ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) ≤
      6 * Real.exp (-u / 2) := by
    calc u ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u)
        ≤ (6 * Real.exp u) * Real.exp (-u * Real.log (u + 2) + 3 * u) :=
          mul_le_mul_of_nonneg_right hu3_le (Real.exp_nonneg _)
      _ = 6 * Real.exp (u + (-u * Real.log (u + 2) + 3 * u)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 6 * Real.exp (-u / 2) := by
          gcongr
          nlinarith
  calc ((Nat.smoothUpToReal x z).card : ℝ)
      ≤ Real.exp 30 * x * u ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := hrankin
    _ = Real.exp 30 * x * (u ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u)) := by ring
    _ ≤ Real.exp 30 * x * (6 * Real.exp (-u / 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 6 * Real.exp 30 * x * Real.exp (-u / 2) := by ring

/-- Auxiliary smooth-number estimate for smoothness parameter $\exp(2 \sqrt{\log x})$ on intervals
up to $X \ge x^\alpha$. -/
private lemma lem_smooth_exp_two_sqrt_log {α : ℝ} (hα0 : 0 < α) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x X : ℝ, X₀ ≤ x → x ^ α ≤ X →
      ((Nat.smoothUpToReal X (Real.exp (2 * Real.sqrt (Real.log x)))).card : ℝ) ≤
        C * X / Real.exp (2 * Real.sqrt (Real.log x)) := by
  set M : ℝ := max 100 ((2 / α) * Real.exp (3 + 8 / α))
  have hM_ge : 100 ≤ M := le_max_left _ _
  have hM_α : (2 / α) * Real.exp (3 + 8 / α) ≤ M := le_max_right _ _
  refine ⟨max (6 * Real.exp 30) 1, by positivity, Real.exp (M ^ 2), fun x X hx hX ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos α) hX
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog_nonneg : 0 ≤ Real.log x := le_trans (sq_nonneg M) hlog_ge
  set t : ℝ := Real.sqrt (Real.log x)
  have ht_ge_M : M ≤ t := by
    rw [show M = Real.sqrt (M ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hlog_ge
  have ht_ge : 100 ≤ t := le_trans hM_ge ht_ge_M
  set z : ℝ := Real.exp (2 * t)
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_ge3 : 3 ≤ z := by
    have : (3 : ℝ) ≤ 2 * t + 1 := by linarith
    exact this.trans (Real.add_one_le_exp (2 * t))
  set u : ℝ := Real.log X / (2 * t)
  have hlogX_ge : α * t ^ 2 ≤ Real.log X := by
    have h1 : Real.log (x ^ α) ≤ Real.log X :=
      Real.log_le_log (Real.rpow_pos_of_pos hx_pos α) hX
    rw [Real.log_rpow hx_pos] at h1
    have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
    rwa [← ht2] at h1
  have hu_ge : (α / 2) * t ≤ u := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * t)]
    nlinarith
  have hu_ge_exp : Real.exp (3 + 8 / α) ≤ u := by
    have h1 : (2 / α) * Real.exp (3 + 8 / α) ≤ t := le_trans hM_α ht_ge_M
    have h2 : Real.exp (3 + 8 / α) ≤ (α / 2) * t := by
      have hpos : 0 < α / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hcancel : (α / 2) * ((2 / α) * Real.exp (3 + 8 / α)) = Real.exp (3 + 8 / α) := by
        field_simp [hα0.ne']
      linarith
    exact le_trans h2 hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu_ge_exp
  have hzu : z ^ u = X := by
    rw [← Real.exp_mul]
    have hmul : 2 * t * u = Real.log X := mul_div_cancel₀ _ (by linarith : 2 * t ≠ 0)
    rw [hmul, Real.exp_log hX_pos]
  by_cases huz : u + 2 ≤ z ^ (1 / 4 : ℝ)
  · have hrankin := Nat.card_smoothUpToReal_rpow_le hz_ge3 hu_pos.le huz
    rw [hzu, Real.log_exp] at hrankin
    have hlog_u2 : 3 + 8 / α ≤ Real.log (u + 2) := by
      rw [← Real.log_exp (3 + 8 / α)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have h4t_le : 4 * t ≤ (8 / α) * u := by
      have := mul_le_mul_of_nonneg_left hu_ge (show 0 ≤ 8 / α by positivity)
      have hcancel : (8 / α) * ((α / 2) * t) = 4 * t := by field_simp [hα0.ne']; ring
      linarith
    have h2t3 : (2 * t) ^ 3 ≤ 6 * Real.exp (2 * t) := pow_three_le_exp_mul (by linarith)
    have hexp_le : (2 * t) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) ≤
        6 * Real.exp (-(2 * t)) := by
      calc (2 * t) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u)
          ≤ (6 * Real.exp (2 * t)) * Real.exp (-u * Real.log (u + 2) + 3 * u) :=
            mul_le_mul_of_nonneg_right h2t3 (Real.exp_nonneg _)
        _ = 6 * Real.exp (2 * t + (-u * Real.log (u + 2) + 3 * u)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ 6 * Real.exp (-(2 * t)) := by
            gcongr
            nlinarith
    calc ((Nat.smoothUpToReal X z).card : ℝ)
        ≤ Real.exp 30 * X * (2 * t) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u) := hrankin
      _ = Real.exp 30 * X * ((2 * t) ^ 3 * Real.exp (-u * Real.log (u + 2) + 3 * u)) := by ring
      _ ≤ Real.exp 30 * X * (6 * Real.exp (-(2 * t))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (6 * Real.exp 30) * X / z := by
          rw [Real.exp_neg]; ring
      _ ≤ max (6 * Real.exp 30) 1 * X / z := by
          gcongr; exact le_max_left _ _
  · push Not at huz
    have hcard := Nat.card_smoothUpToReal_le (X := X) (z := z) (σ := 3 / 4)
      hX_pos.le hz_pos.le (by norm_num)
    have hprod := Nat.prod_primesLE_inv_one_sub_rpow_neg_le_exp z (σ := 3 / 4) le_rfl
    have hsum := sum_primesLE_rpow_neg_three_quarters_le z hz_pos.le
    have hprod_le : ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ≤
        Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) :=
      hprod.trans (Real.exp_le_exp.mpr (by linarith))
    have hzq : z ^ (1 / 4 : ℝ) = Real.exp (t / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hzq_ge : 1 + t / 2 ≤ z ^ (1 / 4 : ℝ) := by
      rw [hzq]; linarith [Real.add_one_le_exp (t / 2)]
    have hXq : X ^ (1 / 4 : ℝ) = Real.exp ((t / 2) * u) := by
      rw [← hzu, ← Real.rpow_mul hz_pos.le, ← Real.exp_mul]; congr 1; ring
    have hexp_bound : Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) * z ≤ X ^ (1 / 4 : ℝ) := by
      rw [hXq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hX_split : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hmain : X ^ (3 / 4 : ℝ) * Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) ≤ X / z := by
      rw [le_div_iff₀ hz_pos]
      calc X ^ (3 / 4 : ℝ) * Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) * z
          = X ^ (3 / 4 : ℝ) * (Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) * z) := by ring
        _ ≤ X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg hX_pos.le _)
        _ = X := hX_split
    calc ((Nat.smoothUpToReal X z).card : ℝ)
        ≤ X ^ (3 / 4 : ℝ) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ := hcard
      _ ≤ X ^ (3 / 4 : ℝ) * Real.exp (4 * z ^ (1 / 4 : ℝ) + 6) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hX_pos.le _)
      _ ≤ X / z := hmain
      _ = 1 * X / z := by ring
      _ ≤ max (6 * Real.exp 30) 1 * X / z := by
          gcongr; exact le_max_right _ _

/-! ### 3. Integers divisible by the square of a large prime factor (Lemma 4.2) -/

/-- Lemma 4.2 of Benli–Dartyge–Dombrowsky–Pollack–Thompson (`arXiv:2607.18981`):
for $x \ge z \ge 2$, the number of integers $n \le x$ whose largest prime factor $P^+(n)$ exceeds
$z$ and satisfies $P^+(n)^2 \mid n$ is at most $2 x / z$. -/
theorem lem_large_prime_sq_dvd :
    ∃ C > 0, ∀ x z : ℝ, 2 ≤ z → z ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ z < (n.maxPrimeFac : ℝ) ∧ n.maxPrimeFac ^ 2 ∣ n)).card : ℝ) ≤
        C * x / z := by
  refine ⟨2, by norm_num, fun x z hz hzx ↦ ?_⟩
  set S := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n ↦ z < (n.maxPrimeFac : ℝ) ∧ n.maxPrimeFac ^ 2 ∣ n)
  have hz_fl_ge2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hsub : S ⊆ (Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊).biUnion
      (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnx⟩, hgt, hsq⟩
    refine Finset.mem_biUnion.mpr ⟨n.maxPrimeFac, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have hlt : ⌊z⌋₊ < n.maxPrimeFac := by
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le (by linarith)) hgt
      omega
    · exact le_trans (Nat.le_of_dvd (by omega) ((dvd_pow_self _ (by norm_num)).trans hsq)) hnx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnx⟩, hsq⟩
  have hcard_dvd : ∀ p : ℕ, 1 ≤ p →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) ≤
        x / ((p : ℝ) ^ 2) := by
    intro p hp
    have hp2_pos : 0 < p ^ 2 := pow_pos hp 2
    have hbij : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n)).card ≤
        (Finset.Icc 1 (⌊x⌋₊ / p ^ 2)).card := by
      apply Finset.card_le_card_of_injOn (fun n ↦ n / p ^ 2)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        rcases hn with ⟨⟨hn1, hnx⟩, hdvd⟩
        refine ⟨?_, Nat.div_le_div_right hnx⟩
        rcases hdvd with ⟨k, rfl⟩
        have hk : 1 ≤ k := by
          by_contra hk0; push Not at hk0
          have : k = 0 := by omega
          subst this; omega
        rwa [Nat.mul_div_cancel_left k hp2_pos]
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
    have hle_nat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n)).card ≤ ⌊x⌋₊ / p ^ 2 := by
      simpa using hbij
    have hle_real : ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) ≤ x / ((p : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2
          = ((⌊x⌋₊ / p ^ 2 * p ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (p ^ 2)
        _ ≤ x := Nat.floor_le (by linarith)
    exact (Nat.cast_le.mpr hle_nat).trans hle_real
  have h1 : (S.card : ℝ) ≤
      ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, x / ((p : ℝ) ^ 2) := by
    calc (S.card : ℝ)
        ≤ (((Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊).biUnion
            (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n))).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊,
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, x / ((p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp ↦ hcard_dvd p (by
            have := (Finset.mem_Icc.mp hp).1; omega)
  have h2 : ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, x / ((p : ℝ) ^ 2) ≤
      x / (⌊z⌋₊ : ℝ) := by
    have hfactor : ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, x / ((p : ℝ) ^ 2) =
        x * ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfactor]
    have htele := sum_Icc_inv_sq_le (a := ⌊z⌋₊ + 1) (b := ⌊x⌋₊) (by omega)
    simp only [Nat.add_sub_cancel] at htele
    calc x * ∑ p ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ x * (1 / (⌊z⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left htele (by linarith)
      _ = x / (⌊z⌋₊ : ℝ) := by ring
  have hz_half : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
    have hlt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
    have hge2 : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hz_fl_ge2
    linarith
  calc (S.card : ℝ) ≤ x / (⌊z⌋₊ : ℝ) := h1.trans h2
    _ ≤ x / (z / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hz_half
    _ = 2 * x / z := by ring

/-! ### 4. Divisibility of $s(m)$ in ranges (Lemma 4.3) and Erratum #3 witness -/

/-- Helper bounding the fiber of `m ∈ A` with fixed `m₁ = m / P⁺(m)` and `q₁ = gcd(s(m₁), q)`
via the Brun–Titchmarsh inequality. -/
private lemma card_fiber_dvd_sumProperDivisors_le {X y₂ : ℝ} {q q₁ m₁ : ℕ}
    (hX_pos : 0 < X) (hy₂_ge : 4 ≤ y₂) (hq : 1 ≤ q) (hq₁_dvd : q₁ ∣ q)
    (hq_le_y : (q : ℝ) ≤ Real.sqrt y₂) (hm₁_pos : 1 ≤ m₁) (hm₁_le : (m₁ : ℝ) ≤ X / y₂)
    (hgcd : Nat.gcd (Nat.sumProperDivisors m₁) q = q₁) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun m ↦
        q ∣ Nat.sumProperDivisors m ∧
        y₂ < (m.maxPrimeFac : ℝ) ∧
        ¬ m.maxPrimeFac ^ 2 ∣ m ∧
        m / m.maxPrimeFac = m₁)).card : ℝ) ≤
      (3 * Real.pi + 4) * (X / (m₁ : ℝ)) /
        (((q / q₁).totient : ℝ) * Real.log (Real.sqrt y₂)) := by
  set F := (Finset.Icc 1 ⌊X⌋₊).filter (fun m ↦
    q ∣ Nat.sumProperDivisors m ∧
    y₂ < (m.maxPrimeFac : ℝ) ∧
    ¬ m.maxPrimeFac ^ 2 ∣ m ∧
    m / m.maxPrimeFac = m₁)
  set q₂ : ℕ := q / q₁
  have hq₁_pos : 0 < q₁ := Nat.pos_of_dvd_of_pos hq₁_dvd hq
  have hq₂_dvd : q₂ ∣ q := Nat.div_dvd_of_dvd hq₁_dvd
  have hq₂_pos : 0 < q₂ := Nat.pos_of_dvd_of_pos hq₂_dvd hq
  have : NeZero q₂ := ⟨hq₂_pos.ne'⟩
  have hy_ge2 : 2 ≤ Real.sqrt y₂ := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt hy₂_ge
  have hy_pos : 0 < Real.sqrt y₂ := by linarith
  have hlog_y_pos : 0 < Real.log (Real.sqrt y₂) := Real.log_pos (by linarith)
  have htot₂_pos : (0 : ℝ) < (q₂.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₂_pos)
  have hm₁_rpos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁_pos
  have hRHS_nonneg : 0 ≤ (3 * Real.pi + 4) * (X / (m₁ : ℝ)) /
      ((q₂.totient : ℝ) * Real.log (Real.sqrt y₂)) := by
    have := Real.pi_pos
    positivity
  by_cases hF : F.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hF
    have hm₀_mem := Finset.mem_filter.mp hm₀
    have hq₁_dvd_sm₁ : q₁ ∣ Nat.sumProperDivisors m₁ := hgcd ▸ Nat.gcd_dvd_left _ _
    have hq₁_dvd_sig : q₁ ∣ ArithmeticFunction.sigma 1 m₁ := by
      have hm₀_p : m₀.maxPrimeFac.Prime := by
        apply Nat.prime_maxPrimeFac_of_one_lt
        have hgt : 1 < m₀.maxPrimeFac := by
          have : (1 : ℝ) < (m₀.maxPrimeFac : ℝ) := by linarith [hm₀_mem.2.2.1]
          exact_mod_cast this
        exact Nat.one_lt_maxPrimeFac_iff.mp hgt
      have hmul : m₁ * m₀.maxPrimeFac = m₀ := by
        rw [← hm₀_mem.2.2.2.2]
        exact Nat.div_mul_cancel Nat.maxPrimeFac_dvd
      have hndvd : ¬ m₀.maxPrimeFac ∣ m₁ := by
        intro hdvd
        apply hm₀_mem.2.2.2.1
        rw [sq]
        refine dvd_trans (mul_dvd_mul_right hdvd m₀.maxPrimeFac) ?_
        rw [hmul]
      have hs_eq : Nat.sumProperDivisors m₀ =
          m₀.maxPrimeFac * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ := by
        calc Nat.sumProperDivisors m₀
            = Nat.sumProperDivisors (m₁ * m₀.maxPrimeFac) :=
                congrArg Nat.sumProperDivisors hmul.symm
          _ = m₀.maxPrimeFac * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ :=
              Nat.sumProperDivisors_mul_prime_of_not_dvd hm₀_p hndvd
      have hq₁_dvd_sum : q₁ ∣ m₀.maxPrimeFac * Nat.sumProperDivisors m₁ +
          ArithmeticFunction.sigma 1 m₁ := by
        rw [← hs_eq]; exact hq₁_dvd.trans hm₀_mem.2.1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hq₁_dvd_sm₁ _)).mp hq₁_dvd_sum
    set u : ℕ := Nat.sumProperDivisors m₁ / q₁
    set v : ℕ := ArithmeticFunction.sigma 1 m₁ / q₁
    have hu_cop : u.Coprime q₂ := by
      dsimp only [u, q₂]
      rw [← hgcd]
      exact Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hq₁_pos)
    have hu_unit : IsUnit (u : ZMod q₂) := (ZMod.isUnit_iff_coprime u q₂).mpr hu_cop
    set a : ZMod q₂ := -(v : ZMod q₂) * ((hu_unit.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)
    have hP_cong : ∀ m ∈ F,
        m.maxPrimeFac.Prime ∧
        (m.maxPrimeFac : ZMod q₂) = a ∧
        q₂ < m.maxPrimeFac ∧
        m.maxPrimeFac ≤ ⌊X / (m₁ : ℝ)⌋₊ := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hm_leX : (m : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hmf.1).2).trans (Nat.floor_le hX_pos.le)
      have hgt1 : 1 < m.maxPrimeFac := by
        have : (1 : ℝ) < (m.maxPrimeFac : ℝ) := by linarith [hmf.2.2.1]
        exact_mod_cast this
      have hp : m.maxPrimeFac.Prime :=
        Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp hgt1)
      have hmul : m₁ * m.maxPrimeFac = m := by
        rw [← hmf.2.2.2.2]
        exact Nat.div_mul_cancel Nat.maxPrimeFac_dvd
      have hndvd : ¬ m.maxPrimeFac ∣ m₁ := by
        intro hdvd
        apply hmf.2.2.2.1
        rw [sq]
        refine dvd_trans (mul_dvd_mul_right hdvd m.maxPrimeFac) ?_
        rw [hmul]
      have hs_eq : Nat.sumProperDivisors m =
          m.maxPrimeFac * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ := by
        calc Nat.sumProperDivisors m
            = Nat.sumProperDivisors (m₁ * m.maxPrimeFac) :=
                congrArg Nat.sumProperDivisors hmul.symm
          _ = m.maxPrimeFac * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ :=
              Nat.sumProperDivisors_mul_prime_of_not_dvd hp hndvd
      have hq₂_dvd_lin : q₂ ∣ m.maxPrimeFac * u + v := by
        have hq_dvd_lin : q₁ * q₂ ∣ q₁ * (m.maxPrimeFac * u + v) := by
          rw [Nat.mul_div_cancel' hq₁_dvd, mul_add, ← mul_assoc, mul_comm q₁ m.maxPrimeFac,
            mul_assoc, Nat.mul_div_cancel' hq₁_dvd_sm₁, Nat.mul_div_cancel' hq₁_dvd_sig, ← hs_eq]
          exact hmf.2.1
        exact (mul_dvd_mul_iff_left hq₁_pos.ne').mp hq_dvd_lin
      have hzero : ((m.maxPrimeFac * u + v : ℕ) : ZMod q₂) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hq₂_dvd_lin
      have hmod : (m.maxPrimeFac : ZMod q₂) = a := by
        have h1 : (m.maxPrimeFac : ZMod q₂) * (u : ZMod q₂) = -(v : ZMod q₂) := by
          push_cast at hzero
          exact eq_neg_of_add_eq_zero_left hzero
        calc (m.maxPrimeFac : ZMod q₂)
            = (m.maxPrimeFac : ZMod q₂) *
                ((hu_unit.unit : (ZMod q₂)ˣ) * (hu_unit.unit⁻¹ : (ZMod q₂)ˣ) : (ZMod q₂)ˣ) := by
                simp
          _ = ((m.maxPrimeFac : ZMod q₂) * (u : ZMod q₂)) *
                ((hu_unit.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
                rw [Units.val_mul, hu_unit.unit_spec, mul_assoc]
          _ = a := by rw [h1]
      have hq₂_lt : q₂ < m.maxPrimeFac := by
        have h1 : (q₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q q₁
        have h2 : Real.sqrt y₂ < y₂ := by
          have hsq : Real.sqrt y₂ ^ 2 = y₂ := Real.sq_sqrt (by linarith)
          nlinarith
        have h3 : (q₂ : ℝ) < (m.maxPrimeFac : ℝ) := by linarith [hmf.2.2.1]
        exact_mod_cast h3
      have hle_fl : m.maxPrimeFac ≤ ⌊X / (m₁ : ℝ)⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ hm₁_rpos]
        have hcast : (m.maxPrimeFac : ℝ) * (m₁ : ℝ) = (m : ℝ) := by
          exact_mod_cast (mul_comm m₁ m.maxPrimeFac ▸ hmul)
        linarith
      exact ⟨hp, hmod, hq₂_lt, hle_fl⟩
    by_cases ha_unit : IsUnit a
    · have hcard_le : F.card ≤ LargeSieve.primeCountMod q₂ a (X / (m₁ : ℝ)) := by
        rw [LargeSieve.primeCountMod_def]
        apply Finset.card_le_card_of_injOn (fun m ↦ m.maxPrimeFac)
        · intro m hm
          rcases hP_cong m (Finset.mem_coe.mp hm) with ⟨hp, hmod, _, hle_fl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp.pos, hle_fl⟩, hp, hmod⟩
        · intro m h1 m' h2 heq
          dsimp only at heq
          have hm1_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.2.2.2
          have hm2_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.2.2.2
          calc m = m / m.maxPrimeFac * m.maxPrimeFac :=
                  (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
            _ = m₁ * m'.maxPrimeFac := by rw [hm1_eq, heq]
            _ = m' / m'.maxPrimeFac * m'.maxPrimeFac := by rw [hm2_eq]
            _ = m' := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
      have h2q₂_le : 2 * (q₂ : ℝ) ≤ X / (m₁ : ℝ) := by
        have h1 : (q₂ : ℝ) ≤ Real.sqrt y₂ :=
          le_trans (by exact_mod_cast Nat.div_le_self q q₁) hq_le_y
        have h2 : 2 * Real.sqrt y₂ ≤ y₂ := by
          have hsq : Real.sqrt y₂ ^ 2 = y₂ := Real.sq_sqrt (by linarith)
          nlinarith
        have h3 : y₂ ≤ X / (m₁ : ℝ) := by
          rw [le_div_iff₀ hm₁_rpos]
          have := (le_div_iff₀ (by linarith : 0 < y₂)).mp hm₁_le
          linarith
        linarith
      have hbt := LargeSieve.brun_titchmarsh_bound ha_unit (x := 0) (y := X / (m₁ : ℝ))
        le_rfl h2q₂_le
      rw [zero_add, LargeSieve.primeCountMod_of_lt_two a (by norm_num : (0 : ℝ) < 2),
        Nat.cast_zero, sub_zero] at hbt
      have hlog_ge : Real.log (Real.sqrt y₂) ≤ Real.log (X / (m₁ : ℝ) / (q₂ : ℝ)) := by
        apply Real.log_le_log hy_pos
        have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_pos
        rw [le_div_iff₀ hq₂_rpos]
        have h1 : (q₂ : ℝ) ≤ Real.sqrt y₂ :=
          le_trans (by exact_mod_cast Nat.div_le_self q q₁) hq_le_y
        have h2 : Real.sqrt y₂ * (q₂ : ℝ) ≤ y₂ := by
          have hsq : Real.sqrt y₂ * Real.sqrt y₂ = y₂ := Real.mul_self_sqrt (by linarith)
          nlinarith
        have h3 : y₂ ≤ X / (m₁ : ℝ) := by
          rw [le_div_iff₀ hm₁_rpos]
          have := (le_div_iff₀ (by linarith : 0 < y₂)).mp hm₁_le
          linarith
        linarith
      calc (F.card : ℝ) ≤ (LargeSieve.primeCountMod q₂ a (X / (m₁ : ℝ)) : ℝ) :=
            Nat.cast_le.mpr hcard_le
        _ ≤ (3 * Real.pi + 4) * (X / (m₁ : ℝ)) /
              ((q₂.totient : ℝ) * Real.log (X / (m₁ : ℝ) / (q₂ : ℝ))) := hbt.le
        _ ≤ (3 * Real.pi + 4) * (X / (m₁ : ℝ)) /
              ((q₂.totient : ℝ) * Real.log (Real.sqrt y₂)) := by
            apply div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity)
              (mul_pos htot₂_pos hlog_y_pos)
            exact mul_le_mul_of_nonneg_left hlog_ge htot₂_pos.le
    · exfalso
      rcases hP_cong m₀ hm₀ with ⟨hp, hmod, hq₂_lt, _⟩
      have hndvd : ¬ m₀.maxPrimeFac ∣ q₂ := Nat.not_dvd_of_pos_of_lt hq₂_pos hq₂_lt
      have hcop : m₀.maxPrimeFac.Coprime q₂ := hp.coprime_iff_not_dvd.mpr hndvd
      have hisu : IsUnit (m₀.maxPrimeFac : ZMod q₂) :=
        (ZMod.isUnit_iff_coprime m₀.maxPrimeFac q₂).mpr hcop
      exact ha_unit (hmod ▸ hisu)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    exact hRHS_nonneg

/-- Helper summing `card_fiber_dvd_sumProperDivisors_le` over `q₁ ∣ q` and `k₁ ≤ X / (y₂ q₁)`. -/
private lemma card_main_dvd_sumProperDivisors_le {X y₂ : ℝ} {q : ℕ}
    (hX_pos : 0 < X) (hy₂_ge4 : 4 ≤ y₂) (hlogX_ge1 : 1 ≤ Real.log X)
    (hlog_y_ge1 : 1 ≤ Real.log (Real.sqrt y₂)) (hq_pos : 1 ≤ q)
    (hq_le_y : (q : ℝ) ≤ Real.sqrt y₂) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ ↦
        q ∣ Nat.sumProperDivisors m ∧
        y₂ < (m.maxPrimeFac : ℝ) ∧
        ¬ m.maxPrimeFac ^ 2 ∣ m)).card : ℝ) ≤
      2 * (3 * Real.pi + 4) * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
  have hy₂_pos : 0 < y₂ := by linarith
  set A₀ := (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ ↦
    q ∣ Nat.sumProperDivisors m ∧
    y₂ < (m.maxPrimeFac : ℝ) ∧
    ¬ m.maxPrimeFac ^ 2 ∣ m)
  let F : ℕ → ℕ → Finset ℕ := fun q₁ k₁ ↦
    (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ ↦
      q ∣ Nat.sumProperDivisors m ∧
      y₂ < (m.maxPrimeFac : ℝ) ∧
      ¬ m.maxPrimeFac ^ 2 ∣ m ∧
      m / m.maxPrimeFac = q₁ * k₁)
  have hA_sub : A₀ ⊆ q.divisors.biUnion (fun q₁ ↦
      ((Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
        (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁)).biUnion
        (fun k₁ ↦ F q₁ k₁)) := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hmf.1
    set P₁ := m.maxPrimeFac
    set m₁ := m / P₁
    set q₁ := Nat.gcd (Nat.sumProperDivisors m₁) q
    have hP₁_gt : 1 < P₁ := by
      have : (1 : ℝ) < (P₁ : ℝ) := by linarith [hmf.2.2.1]
      exact_mod_cast this
    have hP₁_prime : P₁.Prime :=
      Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp hP₁_gt)
    have hmul : m₁ * P₁ = m := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hm₁_pos : 1 ≤ m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with hm0 | hm_pos
      · exfalso
        have : m = 0 := by rw [← hmul, hm0, zero_mul]
        exact absurd this (by have := hIcc.1; omega)
      · exact hm_pos
    have hndvd : ¬ P₁ ∣ m₁ := by
      intro hdvd
      apply hmf.2.2.2
      rw [sq]
      refine dvd_trans (mul_dvd_mul_right hdvd P₁) ?_
      rw [hmul]
    have hq₁_dvd_q : q₁ ∣ q := Nat.gcd_dvd_right _ _
    have hq₁_dvd_sm₁ : q₁ ∣ Nat.sumProperDivisors m₁ := Nat.gcd_dvd_left _ _
    have hs_eq : Nat.sumProperDivisors m =
        P₁ * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ := by
      calc Nat.sumProperDivisors m
          = Nat.sumProperDivisors (m₁ * P₁) := congrArg Nat.sumProperDivisors hmul.symm
        _ = P₁ * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ :=
            Nat.sumProperDivisors_mul_prime_of_not_dvd hP₁_prime hndvd
    have hq₁_dvd_sig : q₁ ∣ ArithmeticFunction.sigma 1 m₁ := by
      have hsum : q₁ ∣ P₁ * Nat.sumProperDivisors m₁ + ArithmeticFunction.sigma 1 m₁ := by
        rw [← hs_eq]; exact hq₁_dvd_q.trans hmf.2.1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hq₁_dvd_sm₁ _)).mp hsum
    have hq₁_dvd_m₁ : q₁ ∣ m₁ := by
      have hadd := Nat.sumProperDivisors_add_self hm₁_pos
      rw [← hadd] at hq₁_dvd_sig
      exact (Nat.dvd_add_right hq₁_dvd_sm₁).mp hq₁_dvd_sig
    set k₁ := m₁ / q₁
    have hm₁_eq : q₁ * k₁ = m₁ := Nat.mul_div_cancel' hq₁_dvd_m₁
    have hk₁_pos : 1 ≤ k₁ := by
      rcases Nat.eq_zero_or_pos k₁ with hk0 | hk_pos
      · exfalso
        have : m₁ = 0 := by rw [← hm₁_eq, hk0, mul_zero]
        omega
      · exact hk_pos
    have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hq₁_dvd_q hq_pos)
    have hk₁_le : k₁ ≤ ⌊X / (y₂ * (q₁ : ℝ))⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (mul_pos hy₂_pos hq₁_rpos)]
      have hm_leX : (m : ℝ) ≤ X :=
        (Nat.cast_le.mpr hIcc.2).trans (Nat.floor_le hX_pos.le)
      have hcast : (m : ℝ) = (q₁ : ℝ) * (k₁ : ℝ) * (P₁ : ℝ) := by
        have : m = q₁ * k₁ * P₁ := by rw [hm₁_eq, hmul]
        exact_mod_cast this
      nlinarith [hmf.2.2.1]
    refine Finset.mem_biUnion.mpr ⟨q₁, Nat.mem_divisors.mpr ⟨hq₁_dvd_q, by omega⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk₁_pos, hk₁_le⟩, by rw [hm₁_eq]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hmf.1, hmf.2.1, hmf.2.2.1, hmf.2.2.2, hm₁_eq.symm⟩
  have hA_sum : (A₀.card : ℝ) ≤ ∑ q₁ ∈ q.divisors,
      ∑ k₁ ∈ (Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
        (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
        ((F q₁ k₁).card : ℝ) := by
    have h1 : A₀.card ≤ ∑ q₁ ∈ q.divisors,
        (((Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
          (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁)).biUnion
          (fun k₁ ↦ F q₁ k₁)).card :=
      (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
    have h2 : ∀ q₁ ∈ q.divisors,
        (((Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
          (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁)).biUnion
          (fun k₁ ↦ F q₁ k₁)).card ≤
        ∑ k₁ ∈ (Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
          (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
          (F q₁ k₁).card := fun _ _ ↦ Finset.card_biUnion_le
    exact_mod_cast h1.trans (Finset.sum_le_sum h2)
  have hinner : ∀ q₁ ∈ q.divisors,
      ∑ k₁ ∈ (Finset.Icc 1 ⌊X / (y₂ * (q₁ : ℝ))⌋₊).filter
        (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
        ((F q₁ k₁).card : ℝ) ≤
      2 * (3 * Real.pi + 4) * X * Real.log X /
        ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) := by
    intro q₁ hq₁
    have hq₁_dvd : q₁ ∣ q := Nat.dvd_of_mem_divisors hq₁
    have hq₁_pos : 1 ≤ q₁ := Nat.pos_of_dvd_of_pos hq₁_dvd hq_pos
    have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pos
    have hq₂_pos : 1 ≤ q / q₁ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hq₁_dvd) hq_pos
    have htot₂_pos : (0 : ℝ) < ((q / q₁).totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₂_pos)
    have hy₂q₁_pos : 0 < y₂ * (q₁ : ℝ) := mul_pos hy₂_pos hq₁_rpos
    set M₁ : ℕ := ⌊X / (y₂ * (q₁ : ℝ))⌋₊
    have hM₁_le_div : (M₁ : ℝ) ≤ X / (y₂ * (q₁ : ℝ)) :=
      Nat.floor_le (div_nonneg hX_pos.le hy₂q₁_pos.le)
    have hterm : ∀ k₁ ∈ (Finset.Icc 1 M₁).filter
        (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
        ((F q₁ k₁).card : ℝ) ≤
        ((3 * Real.pi + 4) * X / ((q₁ : ℝ) * ((q / q₁).totient : ℝ))) * (k₁ : ℝ)⁻¹ := by
      intro k₁ hk₁
      have hkf := Finset.mem_filter.mp hk₁
      have hkIcc := Finset.mem_Icc.mp hkf.1
      have hm₁_pos : 1 ≤ q₁ * k₁ := Nat.mul_pos hq₁_pos hkIcc.1
      have hm₁_le : ((q₁ * k₁ : ℕ) : ℝ) ≤ X / y₂ := by
        have hk_le : (k₁ : ℝ) ≤ X / (y₂ * (q₁ : ℝ)) :=
          (Nat.cast_le.mpr hkIcc.2).trans hM₁_le_div
        rw [le_div_iff₀ hy₂q₁_pos] at hk_le
        rw [Nat.cast_mul, le_div_iff₀ hy₂_pos]
        linarith
      have hfb := card_fiber_dvd_sumProperDivisors_le hX_pos hy₂_ge4 hq_pos hq₁_dvd
        hq_le_y hm₁_pos hm₁_le hkf.2
      have hden_le : ((q / q₁).totient : ℝ) * 1 ≤
          ((q / q₁).totient : ℝ) * Real.log (Real.sqrt y₂) :=
        mul_le_mul_of_nonneg_left hlog_y_ge1 htot₂_pos.le
      calc ((F q₁ k₁).card : ℝ)
          ≤ (3 * Real.pi + 4) * (X / ((q₁ * k₁ : ℕ) : ℝ)) /
              (((q / q₁).totient : ℝ) * Real.log (Real.sqrt y₂)) := hfb
        _ ≤ (3 * Real.pi + 4) * (X / ((q₁ * k₁ : ℕ) : ℝ)) /
              (((q / q₁).totient : ℝ) * 1) :=
            div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity)
              (mul_pos htot₂_pos zero_lt_one) hden_le
        _ = ((3 * Real.pi + 4) * X / ((q₁ : ℝ) * ((q / q₁).totient : ℝ))) * (k₁ : ℝ)⁻¹ := by
            rw [Nat.cast_mul, mul_one]
            have hk₁_rpos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hkIcc.1
            field_simp [hq₁_rpos.ne', hk₁_rpos.ne', htot₂_pos.ne']
    have hharm : ∑ k₁ ∈ Finset.Icc 1 M₁, (k₁ : ℝ)⁻¹ ≤ 2 * Real.log X := by
      rcases Nat.eq_zero_or_pos M₁ with hfl0 | hfl1
      · rw [hfl0]; simp; linarith
      · have h1 := Nat.sum_Icc_inv_le_log_add_one hfl1
        have hfl_le : (M₁ : ℝ) ≤ X := by
          calc (M₁ : ℝ) ≤ X / (y₂ * (q₁ : ℝ)) := hM₁_le_div
            _ ≤ X / 1 := by
                apply div_le_div_of_nonneg_left hX_pos.le zero_lt_one
                have : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_pos
                nlinarith
            _ = X := div_one X
        have hlog_le : Real.log (M₁ : ℝ) ≤ Real.log X :=
          Real.log_le_log (Nat.cast_pos.mpr hfl1) hfl_le
        linarith
    set C₀ : ℝ := (3 * Real.pi + 4) * X / ((q₁ : ℝ) * ((q / q₁).totient : ℝ))
    have hC₀_nonneg : 0 ≤ C₀ := by
      dsimp only [C₀]; have := Real.pi_pos; positivity
    calc ∑ k₁ ∈ (Finset.Icc 1 M₁).filter
            (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
            ((F q₁ k₁).card : ℝ)
        ≤ ∑ k₁ ∈ (Finset.Icc 1 M₁).filter
            (fun k₁ ↦ Nat.gcd (Nat.sumProperDivisors (q₁ * k₁)) q = q₁),
            C₀ * (k₁ : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ ≤ ∑ k₁ ∈ Finset.Icc 1 M₁, C₀ * (k₁ : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg hC₀_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C₀ * ∑ k₁ ∈ Finset.Icc 1 M₁, (k₁ : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ C₀ * (2 * Real.log X) := mul_le_mul_of_nonneg_left hharm hC₀_nonneg
      _ = 2 * (3 * Real.pi + 4) * X * Real.log X / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) := by
          dsimp only [C₀]; ring
  calc (A₀.card : ℝ)
      ≤ ∑ q₁ ∈ q.divisors,
          2 * (3 * Real.pi + 4) * X * Real.log X / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) :=
        hA_sum.trans (Finset.sum_le_sum hinner)
    _ = 2 * (3 * Real.pi + 4) * X * Real.log X *
          ∑ q₁ ∈ q.divisors, (1 : ℝ) / ((q₁ : ℝ) * ((q / q₁).totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (3 * Real.pi + 4) * X * Real.log X *
          ((q.divisors.card : ℝ) / (q.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_divisors_inv_mul_totient_le hq_pos)
          (by have := Real.pi_pos; positivity)
    _ = 2 * (3 * Real.pi + 4) * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
        ring

/-- Lemma 4.3 of Benli–Dartyge–Dombrowsky–Pollack–Thompson (`arXiv:2607.18981`):
for $\alpha \in (0, 1)$, $\beta \in (0, \alpha / 4)$, $X \ge x^\alpha$, and
$y^\beta < q \le y = \exp(\sqrt{\log x})$, the number of integers $m \in (x^\alpha, X]$ with
$q \mid s(m)$ is $O_{\alpha, \beta}((\tau(q) / \varphi(q)) X \log X)$. -/
theorem lem_dvd_sumProperDivisors_range {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ : β < α / 4) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ (x X : ℝ) (q : ℕ),
      X₀ ≤ x → x ^ α ≤ X →
      Real.exp (Real.sqrt (Real.log x)) ^ β < (q : ℝ) →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) →
      (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ) ≤
        C * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
  obtain ⟨C_sm, hCsm_pos, X_sm, h_sm⟩ := lem_smooth_exp_two_sqrt_log hα0
  obtain ⟨C_sq, hCsq_pos, h_sq⟩ := lem_large_prime_sq_dvd
  set M : ℝ := max 10 (1 / β)
  have hM_10 : 10 ≤ M := le_max_left _ _
  have hM_β : 1 / β ≤ M := le_max_right _ _
  have hM_α : 2 / α ≤ M := by
    have h2 : 2 / α ≤ 1 / β := by
      rw [div_le_div_iff₀ hα0 hβ0]; linarith
    exact h2.trans hM_β
  refine ⟨C_sm + C_sq + 2 * (3 * Real.pi + 4), by have := Real.pi_pos; positivity,
    max X_sm (Real.exp (M ^ 2)), fun x X q hx hX hq_lo hq_hi ↦ ?_⟩
  have hx_sm : X_sm ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp (M ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos α) hX
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at this
  have hlog_nonneg : 0 ≤ Real.log x := le_trans (sq_nonneg M) hlog_ge
  set t : ℝ := Real.sqrt (Real.log x)
  have ht_ge_M : M ≤ t := by
    rw [show M = Real.sqrt (M ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hlog_ge
  have ht_10 : 10 ≤ t := le_trans hM_10 ht_ge_M
  set y : ℝ := Real.exp t
  set y₂ : ℝ := Real.exp (2 * t)
  have hy_ge2 : 2 ≤ y := by linarith [Real.add_one_le_exp t]
  have hy_pos : 0 < y := by linarith
  have hy₂_eq : y₂ = y ^ 2 := by
    dsimp only [y₂, y]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  have hsqrt_y₂ : Real.sqrt y₂ = y := by rw [hy₂_eq, Real.sqrt_sq hy_pos.le]
  have hy₂_ge4 : 4 ≤ y₂ := by rw [hy₂_eq]; nlinarith
  have hy₂_le_X : y₂ ≤ X := by
    have h2t_le : 2 * t ≤ α * Real.log x := by
      have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
      have h1 : 2 / α ≤ t := le_trans hM_α ht_ge_M
      have h2 : 2 ≤ α * t := by
        have := (div_le_iff₀ hα0).mp h1
        linarith
      rw [← ht2]; nlinarith
    calc y₂ = Real.exp (2 * t) := rfl
      _ ≤ Real.exp (α * Real.log x) := Real.exp_le_exp.mpr h2t_le
      _ = x ^ α := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      _ ≤ X := hX
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h1 : Real.log y₂ ≤ Real.log X := Real.log_le_log (by linarith) hy₂_le_X
    rw [Real.log_exp] at h1
    linarith
  have hq_ge2 : 2 ≤ q := by
    have hβt : 1 ≤ β * t := by
      have h1 : 1 / β ≤ t := le_trans hM_β ht_ge_M
      have := (div_le_iff₀ hβ0).mp h1
      linarith
    have hyβ_ge : (2 : ℝ) ≤ y ^ β := by
      rw [← Real.exp_mul]
      linarith [Real.add_one_le_exp (t * β)]
    have : (2 : ℝ) < (q : ℝ) := lt_of_le_of_lt hyβ_ge hq_lo
    exact_mod_cast this.le
  have hq_pos : 1 ≤ q := by omega
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have hinv_y₂_le : 1 / y₂ ≤ ((q.divisors.card : ℝ) / (q.totient : ℝ)) * Real.log X := by
    have h1_le_tau : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩⟩
    have htot_le_y : (q.totient : ℝ) ≤ y :=
      (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ (q : ℝ)).trans hq_hi
    have hy_le_y₂ : y ≤ y₂ := by rw [hy₂_eq]; nlinarith
    have h1 : 1 / y₂ ≤ 1 / (q.totient : ℝ) :=
      one_div_le_one_div_of_le htot_pos (htot_le_y.trans hy_le_y₂)
    have h2 : 1 / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right h1_le_tau htot_pos.le
    calc 1 / y₂ ≤ (q.divisors.card : ℝ) / (q.totient : ℝ) := h1.trans h2
      _ = ((q.divisors.card : ℝ) / (q.totient : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((q.divisors.card : ℝ) / (q.totient : ℝ)) * Real.log X :=
          mul_le_mul_of_nonneg_left hlogX_ge1 (by positivity)
  set S := (Finset.Icc 1 ⌊X⌋₊).filter
    (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)
  set S₁ := S.filter (fun m : ℕ ↦ (m.maxPrimeFac : ℝ) ≤ y₂)
  set S₂ := S.filter (fun m : ℕ ↦ y₂ < (m.maxPrimeFac : ℝ) ∧ m.maxPrimeFac ^ 2 ∣ m)
  set A := S.filter (fun m : ℕ ↦ y₂ < (m.maxPrimeFac : ℝ) ∧ ¬ m.maxPrimeFac ^ 2 ∣ m)
  have hS_split : S.card ≤ S₁.card + S₂.card + A.card := by
    have hsub : S ⊆ (S₁ ∪ S₂) ∪ A := by
      intro m hm
      by_cases h1 : (m.maxPrimeFac : ℝ) ≤ y₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩))
      · push Not at h1
        by_cases h2 : m.maxPrimeFac ^ 2 ∣ m
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hS₁_bound :
      (S₁.card : ℝ) ≤ C_sm * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
    have hsub : S₁ ⊆ Nat.smoothUpToReal X y₂ := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hsf := Finset.mem_filter.mp hmf.1
      have hIcc := Finset.mem_Icc.mp hsf.1
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by linarith)]
      exact ⟨hIcc.1, (Nat.cast_le.mpr hIcc.2).trans (Nat.floor_le hX_pos.le), hmf.2⟩
    have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h_sm x X hx_sm hX)
    calc (S₁.card : ℝ) ≤ C_sm * X / y₂ := h1
      _ = C_sm * X * (1 / y₂) := by ring
      _ ≤ C_sm * X * (((q.divisors.card : ℝ) / (q.totient : ℝ)) * Real.log X) :=
          mul_le_mul_of_nonneg_left hinv_y₂_le (by positivity)
      _ = C_sm * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by ring
  have hS₂_bound :
      (S₂.card : ℝ) ≤ C_sq * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
    have hsub : S₂ ⊆ (Finset.Icc 1 ⌊X⌋₊).filter
        (fun m : ℕ ↦ y₂ < (m.maxPrimeFac : ℝ) ∧ m.maxPrimeFac ^ 2 ∣ m) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmf.1).1, hmf.2⟩
    have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (h_sq X y₂ (by linarith) hy₂_le_X)
    calc (S₂.card : ℝ) ≤ C_sq * X / y₂ := h1
      _ = C_sq * X * (1 / y₂) := by ring
      _ ≤ C_sq * X * (((q.divisors.card : ℝ) / (q.totient : ℝ)) * Real.log X) :=
          mul_le_mul_of_nonneg_left hinv_y₂_le (by positivity)
      _ = C_sq * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by ring
  have hA_bound : (A.card : ℝ) ≤
      2 * (3 * Real.pi + 4) * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X := by
    have hsub : A ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ ↦
        q ∣ Nat.sumProperDivisors m ∧
        y₂ < (m.maxPrimeFac : ℝ) ∧
        ¬ m.maxPrimeFac ^ 2 ∣ m) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hsf := Finset.mem_filter.mp hmf.1
      exact Finset.mem_filter.mpr ⟨hsf.1, hsf.2.2, hmf.2.1, hmf.2.2⟩
    have hlog_y_ge1 : 1 ≤ Real.log (Real.sqrt y₂) := by
      rw [hsqrt_y₂, Real.log_exp]; linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_main_dvd_sumProperDivisors_le hX_pos hy₂_ge4 hlogX_ge1 hlog_y_ge1
        hq_pos (hsqrt_y₂.symm ▸ hq_hi))
  have hS_cast : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) + (A.card : ℝ) := by
    exact_mod_cast hS_split
  linarith

/-- Helper inequality `(8 * m + 1) * (8 * m)^2 * m < 2^(7 * m)` for `m ≥ 10`. -/
private lemma erratum_num_ineq (m : ℕ) (hm : 10 ≤ m) :
    (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 < (2 : ℝ) ^ (7 * m) := by
  have hpow4 : ∀ n : ℕ, (n : ℝ) ^ 4 < (2 : ℝ) ^ (4 * n) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, mul_zero, pow_zero]; norm_num
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [zero_add, Nat.cast_one, mul_one]; norm_num
      · have h16 : (2 : ℝ) ^ (4 * (j + 1)) = 16 * (2 : ℝ) ^ (4 * j) := by
          rw [mul_add, mul_one, pow_add]
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [this]; ring
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hstep : ((j + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (j : ℝ) ^ 4 := by
          rw [Nat.cast_add, Nat.cast_one]
          calc ((j : ℝ) + 1) ^ 4 ≤ (2 * (j : ℝ)) ^ 4 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 16 * (j : ℝ) ^ 4 := by ring
        rw [h16]; linarith
  have h2_3m : (640 : ℝ) ≤ (2 : ℝ) ^ (3 * m) :=
    (by norm_num : (640 : ℝ) ≤ (2 : ℝ) ^ 10).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hpoly : (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 ≤ 640 * (m : ℝ) ^ 4 := by
    have h1 : 8 * (m : ℝ) + 1 ≤ 10 * (m : ℝ) := by linarith
    calc (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2
        = 64 * (m : ℝ) ^ 3 * (8 * (m : ℝ) + 1) := by ring
      _ ≤ 64 * (m : ℝ) ^ 3 * (10 * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 640 * (m : ℝ) ^ 4 := by ring
  have hsplit : (2 : ℝ) ^ (7 * m) = (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (4 * m) := by
    rw [← pow_add, show 3 * m + 4 * m = 7 * m by omega]
  rw [hsplit]
  calc (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 ≤ 640 * (m : ℝ) ^ 4 := hpoly
    _ ≤ (2 : ℝ) ^ (3 * m) * (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right h2_3m (pow_nonneg (Nat.cast_nonneg m) 4)
    _ < (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (4 * m) :=
        mul_lt_mul_of_pos_left (hpow4 m) (pow_pos (by norm_num) _)

/-- Erratum witness for the intermediate smooth-number absorption step in the proof of Lemma 4.3
(`arXiv:2607.18981`, Section 4): for any constant $C \in \mathbb{R}$ and any threshold
$X_0 \in \mathbb{R}$, taking $\alpha = 1/2$, $\beta = 1/16$, $X = x^{1/2}$, and $q = 2^{8m} = y$
with $x \ge \max(X_0, 10)$ makes $C (\tau(q) / \varphi(q)) X \log X < X y^{-\alpha/4}$, showing
that $X y^{-\alpha/4}$ cannot be absorbed into $O((\tau(q)/\varphi(q)) X \log X)$ even for
arbitrarily large $x$. -/
theorem erratum_lemma3_smooth_bound_counterexample (C X₀ : ℝ) :
    ∃ x X : ℝ, ∃ q : ℕ,
      X₀ ≤ x ∧ 10 ≤ x ∧ X = x ^ (1 / 2 : ℝ) ∧
      Real.exp (Real.sqrt (Real.log x)) ^ (1 / 16 : ℝ) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) ∧
      C * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X <
        X * Real.exp (Real.sqrt (Real.log x)) ^ (-(1 / 8 : ℝ)) := by
  let m : ℕ := max ⌈max C 1⌉₊ ⌈max X₀ 10⌉₊ + 10
  have hm10 : 10 ≤ m := by omega
  have hC_le : C ≤ (m : ℝ) := by
    have h1 : C ≤ (⌈max C 1⌉₊ : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
    have h2 : (⌈max C 1⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_left ⌈max C 1⌉₊ ⌈max X₀ 10⌉₊).trans (Nat.le_add_right _ 10)
    linarith
  have hX₀_le : X₀ ≤ (m : ℝ) := by
    have h1 : X₀ ≤ (⌈max X₀ 10⌉₊ : ℝ) := (le_max_left X₀ 10).trans (Nat.le_ceil _)
    have h2 : (⌈max X₀ 10⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_right ⌈max C 1⌉₊ ⌈max X₀ 10⌉₊).trans (Nat.le_add_right _ 10)
    linarith
  let k : ℕ := 8 * m
  have hk_pos : 1 ≤ k := by omega
  let q : ℕ := 2 ^ k
  let t : ℝ := (k : ℝ) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have ht_pos : 0 < t := mul_pos (Nat.cast_pos.mpr hk_pos) hlog2_pos
  let x : ℝ := Real.exp (t ^ 2)
  let X : ℝ := x ^ (1 / 2 : ℝ)
  have hx_pos : 0 < x := Real.exp_pos _
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hx_pos _
  have hsqrt : Real.sqrt (Real.log x) = t := by
    dsimp only [x]; rw [Real.log_exp, Real.sqrt_sq ht_pos.le]
  have hexp_t : Real.exp t = (q : ℝ) := by
    dsimp only [t, q]
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    norm_cast
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hle3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) h1
  have ht_ge_4m : 4 * (m : ℝ) ≤ t := by
    have hk_cast : (k : ℝ) = 8 * (m : ℝ) := by dsimp only [k]; push_cast; ring
    dsimp only [t]; rw [hk_cast]; nlinarith
  have hm_rge : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hx_ge_X₀ : X₀ ≤ x := by
    dsimp only [x]
    have h1 : (m : ℝ) ≤ t ^ 2 + 1 := by nlinarith
    exact hX₀_le.trans (h1.trans (Real.add_one_le_exp (t ^ 2)))
  have hx_ge10 : 10 ≤ x := by
    dsimp only [x]
    exact (by nlinarith : (10 : ℝ) ≤ t ^ 2 + 1).trans (Real.add_one_le_exp (t ^ 2))
  have hq_lo : Real.exp (Real.sqrt (Real.log x)) ^ (1 / 16 : ℝ) < (q : ℝ) := by
    rw [hsqrt, hexp_t]
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
      dsimp only [q]; exact_mod_cast Nat.one_lt_pow (by omega) (by norm_num)
    exact (Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (by norm_num : (1 / 16 : ℝ) < 1)).trans_eq
      (Real.rpow_one _)
  have htau : q.divisors.card = k + 1 := by
    dsimp only [q]
    rw [Nat.divisors_prime_pow Nat.prime_two k, Finset.card_map, Finset.card_range]
  have hphi_cast : (q.totient : ℝ) = (q : ℝ) / 2 := by
    have hphi : q.totient = 2 ^ (k - 1) := by
      dsimp only [q]; rw [Nat.totient_prime_pow Nat.prime_two hk_pos]; ring
    rw [hphi]
    dsimp only [q]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, pow_succ]
    push_cast; ring
  have hlogX : Real.log X = t ^ 2 / 2 := by
    dsimp only [X, x]; rw [Real.log_rpow hx_pos, Real.log_exp]; ring
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < 2) k)
  have hpow78 : (q : ℝ) * (q : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (7 * m) := by
    have hexp1 : (1 : ℝ) + (-(1 / 8 : ℝ)) = (7 / 8 : ℝ) := by norm_num
    have h1 : (q : ℝ) * (q : ℝ) ^ (-(1 / 8 : ℝ)) = (q : ℝ) ^ (7 / 8 : ℝ) := by
      calc (q : ℝ) * (q : ℝ) ^ (-(1 / 8 : ℝ))
          = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ))) := (Real.rpow_add hq_rpos _ _).symm
        _ = (q : ℝ) ^ (7 / 8 : ℝ) := congrArg ((q : ℝ) ^ ·) hexp1
    rw [h1]
    dsimp only [q, k]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (8 * m),
      ← Real.rpow_mul (by norm_num)]
    have hexp2 : ((8 * m : ℕ) : ℝ) * (7 / 8 : ℝ) = ((7 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hexp2, Real.rpow_natCast]
  refine ⟨x, X, q, hx_ge_X₀, hx_ge10, rfl, hq_lo, (hsqrt ▸ hexp_t ▸ le_rfl), ?_⟩
  rw [hsqrt, hexp_t, htau, hphi_cast, hlogX]
  have ht_le : t ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg k)).trans_eq (mul_one _)
  have h1 : C * (((k + 1 : ℕ) : ℝ) / ((q : ℝ) / 2)) * (t ^ 2 / 2) ≤
      (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 / (q : ℝ) := by
    have hsimp : C * (((k + 1 : ℕ) : ℝ) / ((q : ℝ) / 2)) * (t ^ 2 / 2) =
        C * ((k : ℝ) + 1) * t ^ 2 / (q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hq_rpos.ne']
    rw [hsimp]
    apply div_le_div_of_nonneg_right _ hq_rpos.le
    have hk_cast : (k : ℝ) = 8 * (m : ℝ) := by dsimp only [k]; push_cast; ring
    have ht2_le : t ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
    have hk1_nonneg : 0 ≤ (k : ℝ) + 1 := add_nonneg (Nat.cast_nonneg k) zero_le_one
    calc C * ((k : ℝ) + 1) * t ^ 2
        ≤ (m : ℝ) * ((k : ℝ) + 1) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hk1_nonneg) (sq_nonneg t)
      _ ≤ (m : ℝ) * ((k : ℝ) + 1) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left ht2_le (mul_nonneg (Nat.cast_nonneg m) hk1_nonneg)
      _ = (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 := by rw [hk_cast]
  have h2 : (m : ℝ) * (8 * (m : ℝ) + 1) * (8 * (m : ℝ)) ^ 2 / (q : ℝ) <
      (q : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [div_lt_iff₀ hq_rpos, mul_comm ((q : ℝ) ^ (-(1 / 8 : ℝ))) (q : ℝ), hpow78]
    exact erratum_num_ineq m hm10
  have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hX_pos
  linarith

end Papers.arxiv_2607_18981
