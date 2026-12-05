module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient

/-!
# Reciprocal Prime Sums in Progressions and Fourth-Moment Bounds

Formalizes Lemma `lem:AP` (`eq:APall`, `eq:APmain`, `eq:APtail`, `eq:CRT`) and Lemma
`lem:fourth` from `arXiv:2611.13753v1`: uniform upper bounds and asymptotics for reciprocal
prime sums $\Lambda_{d,a}(X)$, tail estimates above $y(x)$ and $Q(x)^4$, weighted prime
sums $\sum_{p \le x} (1 + \omega(p - 1))^m / p \ll_m (\log_2 x)^{m+1}$, and the fourth
moment $\mathbb{E}_x \omega(\varphi(n))^4 \ll (\log_2 x)^8$ under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ArithmeticFunction.omega

namespace ArithmeticFunction

private lemma sum_inv_primesMod_filter_le_two_mul_pm {d : ℕ} (hd : 2 ≤ d) {a : ℤ}
    (ha : a = 1 ∨ a = -1) (X : ℝ) :
    (∑ p ∈ (Nat.primesMod d a X).filter (fun p ↦ p ≤ 2 * d), (1 / (p : ℝ))) ≤
      4 / (d.totient : ℝ) := by
  let S := (Nat.primesMod d a X).filter (fun p ↦ p ≤ 2 * d)
  have hmem : ∀ p ∈ S, p = d + 1 ∨ p = d - 1 ∨ p = 2 * d - 1 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpmod, hle⟩
    rcases Nat.mem_primesMod_iff.mp hpmod with ⟨hpr, _, hcongr⟩
    have hp2 : 2 ≤ p := hpr.two_le
    rcases ha with rfl | rfl
    · obtain ⟨k, hk⟩ := Int.ModEq.dvd hcongr.symm
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k < 2 := by nlinarith
      have hkeq : k = 1 := by omega
      subst hkeq; left; omega
    · obtain ⟨k, hk⟩ := Int.ModEq.dvd hcongr.symm
      have hk1 : 1 ≤ k := by nlinarith
      have hk3 : k < 3 := by nlinarith
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · right; left; omega
      · right; right; omega
  have hcard : S.card ≤ 2 := by
    rcases ha with rfl | rfl
    · refine (card_le_card (t := {d + 1}) fun p hp ↦ ?_).trans (by simp)
      rcases mem_filter.mp hp with ⟨hpmod, hle⟩
      rcases Nat.mem_primesMod_iff.mp hpmod with ⟨hpr, _, hcongr⟩
      have hp2 : 2 ≤ p := hpr.two_le
      obtain ⟨k, hk⟩ := Int.ModEq.dvd hcongr.symm
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k < 2 := by nlinarith
      have hkeq : k = 1 := by omega
      subst hkeq; simp only [mem_singleton]; omega
    · refine (card_le_card (t := {d - 1, 2 * d - 1}) fun p hp ↦ ?_).trans card_le_two
      rcases mem_filter.mp hp with ⟨hpmod, hle⟩
      rcases Nat.mem_primesMod_iff.mp hpmod with ⟨hpr, _, hcongr⟩
      have hp2 : 2 ≤ p := hpr.two_le
      obtain ⟨k, hk⟩ := Int.ModEq.dvd hcongr.symm
      have hk1 : 1 ≤ k := by nlinarith
      have hk3 : k < 3 := by nlinarith
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · simp [show p = d - 1 by omega]
      · simp [show p = 2 * d - 1 by omega]
  have hdp : (0 : ℝ) < d := by positivity
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hterm : ∀ p ∈ S, (1 / (p : ℝ)) ≤ 2 / (d : ℝ) := by
    intro p hp
    have hp_ge : (d : ℝ) / 2 ≤ (p : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rcases hmem p hp with hpeq | hpeq | hpeq
      · rw [hpeq]; push_cast; linarith
      · rw [hpeq, Nat.cast_sub (by omega), Nat.cast_one]; linarith
      · rw [hpeq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
    have hp_pos : (0 : ℝ) < p := by linarith [show (0 : ℝ) < (d : ℝ) / 2 by positivity]
    rw [div_le_div_iff₀ hp_pos hdp]; linarith
  have hle_d : (∑ p ∈ S, (1 / (p : ℝ))) ≤ 4 / (d : ℝ) := by
    have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc (∑ p ∈ S, (1 / (p : ℝ))) ≤ (S.card : ℝ) * (2 / (d : ℝ)) :=
            (sum_le_sum hterm).trans (by simp)
      _ ≤ 2 * (2 / (d : ℝ)) := by gcongr
      _ = 4 / (d : ℝ) := by ring
  exact hle_d.trans
    (div_le_div_of_nonneg_left (by norm_num) htp (by exact_mod_cast Nat.totient_le d))

/-- Uniform upper bound (`eq:APall`): for $d \ge 2$, $a \in \{1, -1\}$, and $X \ge 3$,
$\Lambda_{d,a}(X) \le C (1 + \log\log(3X)) / \varphi(d)$. -/
theorem reciprocalPrimeClassSum_le_all :
    ∃ C > 0, ∀ (d : ℕ), 2 ≤ d → ∀ (a : ℤ), a = 1 ∨ a = -1 → ∀ (X : ℝ), 3 ≤ X →
      reciprocalPrimeClassSum d a X ≤
        C * (1 + Real.log (Real.log (3 * X))) / (d.totient : ℝ) := by
  refine ⟨112, by norm_num, fun d hd a ha X hX ↦ ?_⟩
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdp : (0 : ℝ) < d := by positivity
  have h3X_gt : Real.exp 1 < 3 * X :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) (by linarith)
  have hll3X_pos : 0 < Real.log (Real.log (3 * X)) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).mpr h3X_gt)
  rw [reciprocalPrimeClassSum_def,
    ← sum_filter_add_sum_filter_not (Nat.primesMod d a X) (fun p ↦ p ≤ 2 * d)]
  have h1 := sum_inv_primesMod_filter_le_two_mul_pm hd ha X
  have h2 : (∑ p ∈ (Nat.primesMod d a X).filter (fun p ↦ ¬ p ≤ 2 * d), (1 / (p : ℝ))) ≤
      (108 + 36 * Real.log (Real.log (3 * X))) / (d.totient : ℝ) := by
    by_cases hXd : X ≤ 2 * (d : ℝ)
    · have hemp : (Nat.primesMod d a X).filter (fun p ↦ ¬ p ≤ 2 * d) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        rcases mem_filter.mp hp with ⟨hpmod, hgt⟩
        have h2dR : 2 * (d : ℝ) < (p : ℝ) := by exact_mod_cast not_le.mp hgt
        linarith [(Nat.mem_primesMod_iff.mp hpmod).2.1]
      rw [hemp, sum_empty]
      exact div_nonneg (by linarith) htp.le
    · have hgt : 2 * (d : ℝ) < X := not_le.mp hXd
      have hflt : (Nat.primesMod d a X).filter (fun p ↦ ¬ p ≤ 2 * d) =
          (Nat.primesMod d a X).filter (fun p : ℕ ↦ 2 * (d : ℝ) < (p : ℝ)) := by
        ext p; simp only [mem_filter, not_le]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
      rw [hflt]
      have hbt := Nat.sum_inv_primesMod_filter_gt_le_div (by omega : 1 ≤ d) a
        (u := 2 * (d : ℝ)) (z := X) le_rfl hgt.le
      have hdiv2 : 2 * (d : ℝ) / (d : ℝ) = 2 := mul_div_cancel_right₀ 2 hdp.ne'
      have hll2 : -1 ≤ Real.log (Real.log 2) := by
        have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) Real.half_le_log_two
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hle
        linarith [Real.log_two_le_one]
      have hXd_gt2 : 2 < X / (d : ℝ) := (lt_div_iff₀ hdp).mpr hgt
      have hXd_le : X / (d : ℝ) ≤ 3 * X :=
        (div_le_self (by linarith) (by exact_mod_cast (by omega : 1 ≤ d))).trans (by linarith)
      have hllXd_le : Real.log (Real.log (X / (d : ℝ))) ≤ Real.log (Real.log (3 * X)) :=
        Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hXd_le)
      rw [hdiv2] at hbt
      exact hbt.trans (div_le_div_of_nonneg_right (by linarith) htp.le)
  have h1' : 4 / (d.totient : ℝ) + (108 + 36 * Real.log (Real.log (3 * X))) / (d.totient : ℝ) ≤
      112 * (1 + Real.log (Real.log (3 * X))) / (d.totient : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) htp.le
  linarith

private lemma eventually_cutoffQ_le_log_cutoffY :
    ∀ᶠ x : ℝ in atTop, cutoffQ x ≤ Real.log (cutoffY x) := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
  have hexp3 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) :=
    Real.exp_lt_exp.mpr hexp2
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 5040,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
    eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x ht hl3 hx
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hlx_pos : 0 < Real.log x :=
    Real.log_pos (lt_trans (lt_trans hexp1 (lt_trans hexp2 hexp3)) hx)
  set t : ℝ := Real.iterLog 2 x
  have ht_pos : 0 < t := by linarith
  have hexp_t : Real.exp t = Real.log x := by dsimp [t]; exact Real.exp_log hlx_pos
  have hsum : t ^ 7 / 5040 ≤ Real.exp t := by
    have hs := Real.sum_le_exp_of_nonneg ht_pos.le 8
    have hterm :
        t ^ 7 / ((7 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 8, t ^ i / (i.factorial : ℝ) :=
      single_le_sum (f := fun i : ℕ ↦ t ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
        (mem_range.mpr (by decide))
    have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    linarith
  have hlog_t : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have hpow6 : t ^ 6 ≤ t ^ 7 / 5040 := by
    have : t ^ 7 = t * t ^ 6 := by ring
    nlinarith [pow_pos ht_pos 6]
  have hprod : cutoffQ x * Real.iterLog 3 x ≤ Real.log x := by
    rw [cutoffQ_def, Real.iterLog_three, show Real.log (Real.log x) = t from rfl, ← hexp_t]
    calc t ^ 5 * Real.log t ≤ t ^ 5 * t := mul_le_mul_of_nonneg_left hlog_t (by positivity)
      _ = t ^ 6 := by ring
      _ ≤ t ^ 7 / 5040 := hpow6
      _ ≤ Real.exp t := hsum
  rw [log_cutoffY_eq hx0, le_div_iff₀ hl3]
  exact hprod

private lemma primesMod_filter_gt_eq_self {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {a : ℤ}
    (ha : a = 1 ∨ a = -1) (y : ℝ) :
    (Nat.primesMod q a y).filter (fun p ↦ q < p) = Nat.primesMod q a y := by
  refine filter_true_of_mem fun p hp ↦ ?_
  rcases Nat.mem_primesMod_iff.mp hp with ⟨hp_pr, _, hmod⟩
  by_contra hle
  have hpq : p ≤ q := not_lt.mp hle
  have hp2 : 2 ≤ p := hp_pr.two_le
  rcases ha with rfl | rfl
  · obtain ⟨k, hk⟩ := Int.ModEq.dvd hmod.symm
    have hk1 : 1 ≤ k := by nlinarith
    have : q < p := by nlinarith
    omega
  · obtain ⟨k, hk⟩ := Int.ModEq.dvd hmod.symm
    have hk1 : 1 ≤ k := by nlinarith
    have hk2 : k < 2 := by nlinarith
    have hkeq : k = 1 := by omega
    subst hkeq
    have hpeq : p = q - 1 := by omega
    have h2dvd : 2 ∣ q - 1 := (hq.even_sub_one (by omega)).two_dvd
    have hp_eq2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp (hpeq ▸ h2dvd)).symm
    omega

/-- Uniform asymptotic (`eq:APmain`): for primes $5 \le q \le Q(x)$ and $a \in \{1, -1\}$,
$\Lambda_{q,a}(y(x)) = (\log_2 x - \log_4 x)/(q - 1) + O(\log(2q)/q)$. -/
theorem abs_reciprocalPrimeClassSum_sub_le_main :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q → (q : ℝ) ≤ cutoffQ x →
      ∀ (a : ℤ), a = 1 ∨ a = -1 →
        |reciprocalPrimeClassSum q a (cutoffY x) -
            (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1)| ≤
          C * Real.log (2 * (q : ℝ)) / (q : ℝ) := by
  obtain ⟨C₁, hC₁, hmain⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  refine ⟨3 * C₁, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
    eventually_cutoffQ_le_log_cutoffY,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (Real.exp (Real.exp 1))]
    with x hx hQlogY hl2_ge
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hee_le_Q : Real.exp (Real.exp 1) ≤ cutoffQ x := by
    rw [cutoffQ_def]
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 :=
      by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h1 : 1 ≤ Real.iterLog 2 x := le_trans (hexp1.trans (Real.exp_le_exp.mpr hexp1)) hl2_ge
    exact hl2_ge.trans (le_self_pow₀ h1 (by omega))
  have hy_ge : Real.exp (Real.exp 1) ≤ cutoffY x :=
    hee_le_Q.trans (hQlogY.trans ((Real.log_le_sub_one_of_pos (cutoffY_pos_of_pos hx0)).trans (by
      linarith)))
  intro q hq hq5 hqQ a ha
  have hcop : IsCoprime a (q : ℤ) :=
    ha.elim (fun h ↦ h ▸ isCoprime_one_left) (fun h ↦ h ▸ isCoprime_one_left.neg_left)
  have hq_logY : (q : ℝ) ≤ (Real.log (cutoffY x)) ^ (1 : ℝ) := by
    simpa [Real.rpow_one] using hqQ.trans hQlogY
  have hres := hmain q hq.one_le a hcop (cutoffY x) hy_ge hq_logY
  rw [primesMod_filter_gt_eq_self hq hq5 ha] at hres
  have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
  have hllY : Real.log (Real.log (cutoffY x)) = Real.iterLog 2 x - Real.iterLog 4 x := by
    rw [← Real.iterLog_two]; exact log_log_cutoffY_eq hx
  rw [htot, hllY, ← reciprocalPrimeClassSum_def] at hres
  refine hres.trans ?_
  have hqp : (0 : ℝ) < q := by positivity
  have h5 : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlog2q : 1 + Real.log (q : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.half_le_log_two]
    have h2 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
    rw [Real.log_mul two_ne_zero hqp.ne']; linarith
  have hq_frac : (2 : ℝ) / ((q : ℝ) - 1) ≤ 3 / (q : ℝ) := by
    rw [div_le_div_iff₀ hq1 hqp]; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * q))
  calc C₁ * (1 + Real.log (q : ℝ)) / ((q : ℝ) - 1)
      ≤ C₁ * (2 * Real.log (2 * (q : ℝ))) / ((q : ℝ) - 1) := by gcongr
    _ = C₁ * Real.log (2 * (q : ℝ)) * (2 / ((q : ℝ) - 1)) := by ring
    _ ≤ C₁ * Real.log (2 * (q : ℝ)) * (3 / (q : ℝ)) := by gcongr
    _ = 3 * C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) := by ring

/-- Tail bound (`eq:APtail`): for $1 \le d \le Q(x)^2$ and any residue class $b \pmod d$,
$\sum_{y(x) < p \le x,\, p \equiv b \pmod d} 1/p \le C (1 + \log_4 x) / \varphi(d)$. -/
theorem sum_inv_primesMod_Ioc_le_tail :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (d : ℕ), 1 ≤ d → (d : ℝ) ≤ (cutoffQ x) ^ 2 →
      ∀ (b : ℤ),
        ∑ p ∈ (Nat.primesMod d b x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)), (1 / (p : ℝ)) ≤
          C * (1 + Real.iterLog 4 x) / (d.totient : ℝ) := by
  refine ⟨108, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
    eventually_cutoff_ranges, (Real.tendsto_iterLog_atTop 4).eventually_gt_atTop 0]
    with x hx hcut hl4
  rcases hcut with ⟨h2ltY, hYltX, hQ4ltY⟩
  intro d hd hdQ2 b
  have hd2 : (d : ℝ) ^ 2 ≤ cutoffY x := by
    calc (d : ℝ) ^ 2 ≤ ((cutoffQ x) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hdQ2 2
      _ = (cutoffQ x) ^ 4 := by ring
      _ ≤ cutoffY x := hQ4ltY.le
  have hbt := Nat.sum_inv_primesMod_filter_gt_le hd b h2ltY.le hd2 hYltX.le
  have hllY : Real.log (Real.log (cutoffY x)) = Real.iterLog 2 x - Real.iterLog 4 x := by
    rw [← Real.iterLog_two]; exact log_log_cutoffY_eq hx
  rw [hllY, show Real.log (Real.log x) = Real.iterLog 2 x from rfl] at hbt
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  exact hbt.trans (div_le_div_of_nonneg_right (by linarith) htp.le)

/-- CRT tail bound (`eq:CRT`): for distinct primes $q, \ell \le Q(x)$ and any residue class
$b \pmod{q\ell}$, $\sum_{Q(x)^4 < p \le y(x),\, p \equiv b \pmod{q\ell}} 1/p \le
C \log_2 x / (q\ell)$. -/
theorem sum_inv_primesMod_crt_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q ℓ : ℕ), q.Prime → ℓ.Prime → q ≠ ℓ →
      (q : ℝ) ≤ cutoffQ x → (ℓ : ℝ) ≤ cutoffQ x → ∀ (b : ℤ),
        ∑ p ∈ (Nat.primesMod (q * ℓ) b (cutoffY x)).filter
            (fun p : ℕ ↦ (cutoffQ x) ^ 4 < (p : ℝ)), (1 / (p : ℝ)) ≤
          C * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) := by
  refine ⟨576, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
    eventually_cutoff_ranges, (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 2,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0]
    with x hx hcut hl2 hl3 hl4
  rcases hcut with ⟨_, _, hQ4ltY⟩
  intro q ℓ hq hℓ hne hqQ hℓQ b
  have hQ2 : 2 ≤ cutoffQ x := by
    rw [cutoffQ_def]; exact hl2.trans (le_self_pow₀ (by linarith) (by omega))
  have hQ4_ge2 : 2 ≤ (cutoffQ x) ^ 4 :=
    (by norm_num : (2 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hQ2 4)
  have hql_sq : ((q * ℓ : ℕ) : ℝ) ^ 2 ≤ (cutoffQ x) ^ 4 := by
    have hmul : ((q * ℓ : ℕ) : ℝ) ≤ (cutoffQ x) ^ 2 := by
      push_cast
      calc (q : ℝ) * (ℓ : ℝ) ≤ cutoffQ x * cutoffQ x :=
            mul_le_mul hqQ hℓQ (Nat.cast_nonneg ℓ) (by linarith)
        _ = (cutoffQ x) ^ 2 := by ring
    calc ((q * ℓ : ℕ) : ℝ) ^ 2 ≤ ((cutoffQ x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmul 2
      _ = (cutoffQ x) ^ 4 := by ring
  have hbt := Nat.sum_inv_primesMod_filter_gt_le (d := q * ℓ)
    (Nat.succ_le_of_lt (mul_pos hq.pos hℓ.pos)) b hQ4_ge2 hql_sq hQ4ltY.le
  have hllY : Real.log (Real.log (cutoffY x)) = Real.iterLog 2 x - Real.iterLog 4 x := by
    rw [← Real.iterLog_two]; exact log_log_cutoffY_eq hx
  have hllQ4_pos : 0 ≤ Real.log (Real.log ((cutoffQ x) ^ 4)) := by
    have hlogQ4 : Real.log ((cutoffQ x) ^ 4) = 20 * Real.iterLog 3 x := by
      rw [cutoffQ_def, ← pow_mul, Real.log_pow, Real.iterLog_three, Real.iterLog_succ]; norm_num
    rw [hlogQ4]; exact Real.log_nonneg (by linarith)
  have htot_ge : (q : ℝ) * (ℓ : ℝ) / 4 ≤ ((q * ℓ).totient : ℝ) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hq hℓ).mpr hne),
      Nat.totient_prime hq, Nat.totient_prime hℓ]
    push_cast [hq.one_le, hℓ.one_le]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    nlinarith
  have htp : (0 : ℝ) < (q * ℓ).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (mul_pos hq.pos hℓ.pos)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hql_pos : (0 : ℝ) < (q : ℝ) * (ℓ : ℝ) := mul_pos hq_pos hℓ_pos
  refine hbt.trans ?_
  calc 36 * (3 + Real.log (Real.log (cutoffY x)) - Real.log (Real.log ((cutoffQ x) ^ 4))) /
          ((q * ℓ).totient : ℝ)
      ≤ 36 * (4 * Real.iterLog 2 x) / ((q * ℓ).totient : ℝ) := by gcongr; linarith
    _ = 144 * Real.iterLog 2 x / ((q * ℓ).totient : ℝ) := by ring
    _ ≤ 144 * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ) / 4) := by gcongr
    _ = 576 * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) := by ring

private lemma one_add_pow_le_sum_choose (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    ((1 + (t : ℝ)) ^ m) ≤
      (max ((2 * m + 1 : ℝ) ^ m) ((4 : ℝ) ^ m * (m.factorial : ℝ))) *
        ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by
  have hnonneg : ∀ j ∈ range (m + 1), (0 : ℝ) ≤ ((t.choose j : ℕ) : ℝ) :=
    fun _ _ ↦ Nat.cast_nonneg _
  by_cases ht : t < 2 * m
  · have h1t : (1 + (t : ℝ)) ≤ (2 * m + 1 : ℝ) := by
      have : (t : ℝ) ≤ 2 * m := by exact_mod_cast ht.le
      linarith
    have h0 : (1 : ℝ) ≤ ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by
      simpa using single_le_sum hnonneg (mem_range.mpr (Nat.succ_pos m))
    calc (1 + (t : ℝ)) ^ m ≤ (2 * m + 1 : ℝ) ^ m * 1 := by
          linarith [pow_le_pow_left₀ (by positivity) h1t m]
      _ ≤ (2 * m + 1 : ℝ) ^ m * ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by gcongr
      _ ≤ max ((2 * m + 1 : ℝ) ^ m) ((4 : ℝ) ^ m * (m.factorial : ℝ)) *
            ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by gcongr; exact le_max_left _ _
  · have ht_ge : 2 * m ≤ t := not_lt.mp ht
    have h1t : (1 + (t : ℝ)) ≤ 2 * (t : ℝ) := by
      have : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
      linarith
    have hdesc : (t : ℝ) ^ m ≤ (2 : ℝ) ^ m * ((m.factorial : ℝ) * (t.choose m : ℝ)) := by
      have hprod : t ^ m ≤ 2 ^ m * t.descFactorial m := by
        rw [Nat.descFactorial_eq_prod_range]
        have htm : t ^ m = ∏ _i ∈ range m, t := by simp
        have h2m : 2 ^ m = ∏ _i ∈ range m, 2 := by simp
        rw [htm, h2m, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun k hk ↦ by have := mem_range.mp hk; omega
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
      exact_mod_cast hprod
    have hpow : (1 + (t : ℝ)) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * (t.choose m : ℝ) := by
      calc (1 + (t : ℝ)) ^ m ≤ (2 * (t : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h1t m
        _ = (2 : ℝ) ^ m * (t : ℝ) ^ m := by ring
        _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * ((m.factorial : ℝ) * (t.choose m : ℝ))) := by gcongr
        _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (m.factorial : ℝ) * (t.choose m : ℝ) := by ring
        _ = (4 : ℝ) ^ m * (m.factorial : ℝ) * (t.choose m : ℝ) := by rw [← mul_pow]; norm_num
    have hchoose_le := single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_self m))
    calc (1 + (t : ℝ)) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * (t.choose m : ℝ) := hpow
      _ ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) *
            ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by gcongr
      _ ≤ max ((2 * m + 1 : ℝ) ^ m) ((4 : ℝ) ^ m * (m.factorial : ℝ)) *
            ∑ j ∈ range (m + 1), ((t.choose j : ℕ) : ℝ) := by gcongr; exact le_max_right _ _

private lemma choose_omega_sub_one_eq_card_dvd {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    {x : ℝ} (hpx : p ≤ ⌊x⌋₊) :
    (ω (p - 1)).choose j =
      (((Icc 2 ⌊x⌋₊).filter (fun d ↦ Squarefree d ∧ ω d = j)).filter
        (fun d ↦ d ∣ p - 1)).card := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ ∏ q ∈ S, q) ?_ ?_ ?_
  · intro S hS
    rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hsub hq)
    have hd_dvd : ∏ q ∈ S, q ∣ p - 1 :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd (p - 1))
    have hd_le : ∏ q ∈ S, q ≤ ⌊x⌋₊ :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd_dvd).trans ((Nat.sub_le p 1).trans hpx)
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (by omega : 0 < S.card)
    have hd_ge2 : 2 ≤ ∏ q ∈ S, q := (hS_pr q₀ hq₀).two_le.trans
      (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (hS_pr q hq).pos) (Finset.dvd_prod_of_mem _ hq₀))
    have hsqf : Squarefree (∏ q ∈ S, q) := by
      have hsq := Nat.squarefree_prod_primeFactors (∏ q ∈ S, q)
      rwa [Nat.primeFactors_prod hS_pr] at hsq
    have hom : ω (∏ q ∈ S, q) = j := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        Nat.primeFactors_prod hS_pr, hcard]
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨⟨hd_ge2, hd_le⟩, hsqf, hom⟩, hd_dvd⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 : ∀ q ∈ S₁, q.Prime :=
      fun q hq ↦ Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hS₁).1 hq)
    have h2 : ∀ q ∈ S₂, q.Prime :=
      fun q hq ↦ Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hS₂).1 hq)
    have := congr_arg Nat.primeFactors heq
    rwa [Nat.primeFactors_prod h1, Nat.primeFactors_prod h2] at this
  · intro d hd
    simp only [mem_filter, mem_Icc] at hd
    rcases hd with ⟨⟨_, hsqf, hom⟩, hdvd⟩
    refine ⟨d.primeFactors, mem_powersetCard.mpr ⟨?_, ?_⟩,
        Nat.prod_primeFactors_of_squarefree hsqf⟩
    · exact Nat.primeFactors_mono hdvd (Nat.sub_pos_of_lt hp.one_lt).ne'
    · simpa [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] using hom

private lemma sum_inv_totient_squarefree_le (j : ℕ) (x : ℝ) :
    (∑ d ∈ (Icc 2 ⌊x⌋₊).filter (fun d ↦ Squarefree d ∧ ω d = j), (1 / (d.totient : ℝ))) ≤
      (2 * EulerProduct.mertensSecondSum x) ^ j := by
  let D := (Icc 2 ⌊x⌋₊).filter (fun d ↦ Squarefree d ∧ ω d = j)
  let P := Nat.primesLE ⌊x⌋₊
  let T := Fintype.piFinset fun _ : Fin j ↦ P
  have hrep : ∀ d ∈ D, ∃ f ∈ T, ∏ i : Fin j, f i = d ∧
      (d.totient : ℝ) = ∏ i : Fin j, ((f i : ℝ) - 1) := by
    intro d hd
    rcases mem_filter.mp hd with ⟨hdIcc, hsqf, hom⟩
    have hd_pos : 0 < d := by linarith [(mem_Icc.mp hdIcc).1]
    have hd_le : d ≤ ⌊x⌋₊ := (mem_Icc.mp hdIcc).2
    have hcard : d.primeFactors.card = j := by
      simpa [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] using hom
    let e : Fin j ≃ d.primeFactors := (Finset.equivFinOfCardEq hcard).symm
    let f : Fin j → ℕ := fun i ↦ (e i).1
    refine ⟨f, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, ?_⟩
    · have hmem : f i ∈ d.primeFactors := (e i).2
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hmem)).trans hd_le,
        Nat.prime_of_mem_primeFactors hmem⟩
    · have hprod_coe : (∏ i : Fin j, f i) = ∏ q : d.primeFactors, (q : ℕ) :=
        Equiv.prod_comp e (fun q : d.primeFactors ↦ (q : ℕ))
      rw [hprod_coe, Finset.prod_coe_sort d.primeFactors (fun q ↦ q)]
      exact Nat.prod_primeFactors_of_squarefree hsqf
    · have htot_nat : d.totient = ∏ i : Fin j, ((f i) - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul d, Nat.prod_primeFactors_of_squarefree hsqf,
          Nat.div_self hd_pos, one_mul,
          ← Finset.prod_coe_sort d.primeFactors (fun q ↦ q - 1),
          ← Equiv.prod_comp e (fun q : d.primeFactors ↦ (q : ℕ) - 1)]
      rw [htot_nat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpr : (f i).Prime := Nat.prime_of_mem_primeFactors (e i).2
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
  choose F hFT hFprod hFtot using hrep
  have hsum_eq : (∑ d ∈ D, (1 / (d.totient : ℝ))) =
      ∑ d ∈ D.attach, ∏ i : Fin j, (1 / ((F d.1 d.2 i : ℝ) - 1)) := by
    rw [← Finset.sum_attach (s := D)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hFtot d.1 d.2, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (one_div _).symm
  have hinj_F : Set.InjOn (fun d : ↥D ↦ F d.1 d.2) (D.attach : Set ↥D) :=
    fun d₁ _ d₂ _ heq ↦ by
      have h1 := hFprod d₁.1 d₁.2
      have h2 := hFprod d₂.1 d₂.2
      dsimp only at heq
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
  have hle_T : (∑ d ∈ D.attach, ∏ i : Fin j, (1 / ((F d.1 d.2 i : ℝ) - 1))) ≤
      ∑ f ∈ T, ∏ i : Fin j, (1 / ((f i : ℝ) - 1)) := by
    rw [← Finset.sum_image (f := fun f : Fin j → ℕ ↦ ∏ i : Fin j, (1 / ((f i : ℝ) - 1)))
      hinj_F]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_) (fun f hf _ ↦ ?_)
    · rcases mem_image.mp hf with ⟨d, _, rfl⟩; exact hFT d.1 d.2
    · refine Finset.prod_nonneg fun i _ ↦ ?_
      have : (2 : ℝ) ≤ f i := by
        exact_mod_cast (Nat.mem_primesLE.mp (Fintype.mem_piFinset.mp hf i)).2.two_le
      have : 0 ≤ (f i : ℝ) - 1 := by linarith
      positivity
  have hT_pow : (∑ f ∈ T, ∏ i : Fin j, (1 / ((f i : ℝ) - 1))) =
      (∑ q ∈ P, (1 / ((q : ℝ) - 1))) ^ j := by rw [Finset.sum_pow']
  have hP_le : (∑ q ∈ P, (1 / ((q : ℝ) - 1))) ≤ 2 * EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
    rw [one_div, mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hP_nn : 0 ≤ ∑ q ∈ P, (1 / ((q : ℝ) - 1)) := Finset.sum_nonneg fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    positivity
  exact hsum_eq.trans_le (hle_T.trans (hT_pow.trans_le (pow_le_pow_left₀ hP_nn hP_le j)))

private lemma sum_primesLE_choose_omega_div_le (j : ℕ) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose j : ℝ) / (p : ℝ) ≤
        C * (Real.iterLog 2 x) ^ (j + 1) := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  let M : ℝ := 17 + |EulerProduct.meisselMertensConstant|
  have hmert_aux : ∀ {x : ℝ}, Real.exp (Real.exp 1) ≤ x →
      EulerProduct.mertensSecondSum x ≤
        Real.iterLog 2 x + |EulerProduct.meisselMertensConstant| + 15 :=
    fun {x} hx ↦ by
      have h2x : (2 : ℝ) ≤ x := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        exact le_trans h2e.le (le_trans (Real.exp_le_exp.mpr hexp1.le) hx)
      have hmert :=
        EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2x
      have hlogx : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ((Real.exp_le_exp.mpr hexp1.le).trans hx)
      have habs := (abs_le.mp hmert).2
      have hdiv : 15 / Real.log x ≤ 15 := div_le_self (by norm_num) hlogx
      linarith [le_abs_self EulerProduct.meisselMertensConstant,
        show Real.log (Real.log x) = Real.iterLog 2 x from rfl]
  rcases j with _ | j
  · refine ⟨M, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1] with x hx hl2
    simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one]
    rw [← EulerProduct.mertensSecondSum_eq]
    have h1 := hmert_aux hx
    nlinarith [abs_nonneg EulerProduct.meisselMertensConstant]
  · obtain ⟨C₁, hC₁, hAP⟩ := reciprocalPrimeClassSum_le_all
    refine ⟨C₁ * 2 * (2 * M) ^ (j + 1) + 1, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (Real.exp (Real.exp 1)),
      (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 2] with x hx3 hxee hl2
    let D := (Icc 2 ⌊x⌋₊).filter (fun d ↦ Squarefree d ∧ ω d = j + 1)
    have hswap :
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose (j + 1) : ℝ) / (p : ℝ)) =
          ∑ d ∈ D, reciprocalPrimeClassSum d 1 x := by
      have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
          ((ω (p - 1)).choose (j + 1) : ℝ) / (p : ℝ) =
            ∑ d ∈ D, if d ∣ p - 1 then (1 / (p : ℝ)) else 0 := by
        intro p hp
        rcases Nat.mem_primesLE.mp hp with ⟨hpx, hpr⟩
        rw [choose_omega_sub_one_eq_card_dvd hpr (Nat.succ_pos j) hpx,
          Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_div, one_div]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [reciprocalPrimeClassSum_def]
      have hflt : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d ∣ p - 1) = Nat.primesMod d 1 x := by
        ext p
        rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesMod_iff]
        refine ⟨fun ⟨⟨hpx, hpr⟩, hdvd⟩ ↦ ⟨hpr, (Nat.le_floor_iff (by linarith)).mp hpx, ?_⟩,
          fun ⟨hpr, hpx, hmod⟩ ↦ ⟨⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hpr⟩, ?_⟩⟩
        · exact Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' hpr.one_le).mpr hdvd).symm
        · exact (Nat.modEq_iff_dvd' hpr.one_le).mp (Int.natCast_modEq_iff.mp hmod.symm)
      rw [← hflt, Finset.sum_filter]
    have hlog3x : 1 + Real.log (Real.log (3 * x)) ≤ 2 * Real.iterLog 2 x := by
      have hl3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith)
      have hlogx : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ((Real.exp_le_exp.mpr hexp1.le).trans hxee)
      have hlog3_le : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
      have hl3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
      have hll_le : Real.log (Real.log (3 * x)) ≤ Real.log 2 + Real.iterLog 2 x := by
        have h := Real.log_le_log hl3x_pos (by linarith : Real.log (3 * x) ≤ 2 * Real.log x)
        rw [Real.log_mul two_ne_zero (by linarith), ← Real.iterLog_two] at h
        exact h
      linarith [Real.log_two_le_one]
    have hmert_le : EulerProduct.mertensSecondSum x ≤ M * Real.iterLog 2 x := by
      have h1 := hmert_aux hxee
      nlinarith [abs_nonneg EulerProduct.meisselMertensConstant]
    have hD_le : (∑ d ∈ D, reciprocalPrimeClassSum d 1 x) ≤
        C₁ * (1 + Real.log (Real.log (3 * x))) * ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd2 : 2 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
      simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using
        hAP d hd2 1 (Or.inl rfl) x hx3
    have hinv_le : (∑ d ∈ D, (1 / (d.totient : ℝ))) ≤ (2 * M * Real.iterLog 2 x) ^ (j + 1) := by
      have hm_nn : 0 ≤ 2 * EulerProduct.mertensSecondSum x := by
        have : 0 ≤ EulerProduct.mertensSecondSum x := by
          rw [EulerProduct.mertensSecondSum_eq]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      exact (sum_inv_totient_squarefree_le (j + 1) x).trans
        (pow_le_pow_left₀ hm_nn (by linarith) (j + 1))
    have hlog3x_nn : 0 ≤ 1 + Real.log (Real.log (3 * x)) := by
      have h3x : Real.exp 1 < 3 * x := lt_trans Real.exp_one_lt_d9 (by linarith)
      linarith [Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).mpr h3x)]
    have hD_nn : 0 ≤ ∑ d ∈ D, (1 / (d.totient : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hswap]
    calc (∑ d ∈ D, reciprocalPrimeClassSum d 1 x)
        ≤ C₁ * (1 + Real.log (Real.log (3 * x))) * ∑ d ∈ D, (1 / (d.totient : ℝ)) := hD_le
      _ ≤ C₁ * (2 * Real.iterLog 2 x) * (2 * M * Real.iterLog 2 x) ^ (j + 1) := by gcongr
      _ = C₁ * 2 * (2 * M) ^ (j + 1) * (Real.iterLog 2 x) ^ (j + 1 + 1) := by
          rw [mul_pow, pow_succ (Real.iterLog 2 x) (j + 1)]; ring
      _ ≤ (C₁ * 2 * (2 * M) ^ (j + 1) + 1) * (Real.iterLog 2 x) ^ (j + 1 + 1) := by
          have : 0 ≤ (Real.iterLog 2 x) ^ (j + 1 + 1) := by positivity
          nlinarith

/-- Moment bound (`lem:fourth`, first estimate): for each fixed $m \ge 1$,
$\sum_{p \le x} (1 + \omega(p - 1))^m / p \ll_m (\log_2 x)^{m + 1}$. -/
theorem sum_primesLE_one_add_omega_pow_div_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((1 + (ω (p - 1) : ℝ)) ^ m) / (p : ℝ) ≤
        C * (Real.iterLog 2 x) ^ (m + 1) := by
  let A : ℝ := max ((2 * m + 1 : ℝ) ^ m) ((4 : ℝ) ^ m * (m.factorial : ℝ))
  have hA : 0 < A := by positivity
  have hch : ∀ j ∈ range (m + 1), ∃ Cj > 0, ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose j : ℝ) / (p : ℝ) ≤
        Cj * (Real.iterLog 2 x) ^ (j + 1) :=
    fun j _ ↦ sum_primesLE_choose_omega_div_le j
  choose Cfun hCpos hCev using hch
  let Ctot : ℝ := A * (∑ j ∈ (range (m + 1)).attach, Cfun j.1 j.2) + 1
  have hCtot : 0 < Ctot := by
    have : 0 ≤ ∑ j ∈ (range (m + 1)).attach, Cfun j.1 j.2 :=
      Finset.sum_nonneg fun j _ ↦ (hCpos j.1 j.2).le
    positivity
  refine ⟨Ctot, hCtot, ?_⟩
  have hev_all : ∀ᶠ x : ℝ in atTop, ∀ j : range (m + 1),
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose j.1 : ℝ) / (p : ℝ) ≤
        Cfun j.1 j.2 * (Real.iterLog 2 x) ^ (j.1 + 1) :=
    Filter.eventually_all.mpr fun j ↦ hCev j.1 j.2
  filter_upwards [hev_all, (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1] with x hx hl2
  have hpt : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ((1 + (ω (p - 1) : ℝ)) ^ m) / (p : ℝ) ≤
      A * ∑ j ∈ range (m + 1), ((ω (p - 1)).choose j : ℝ) / (p : ℝ) := fun p _ ↦ by
    simpa [A, mul_div_assoc, Finset.sum_div] using
      div_le_div_of_nonneg_right (one_add_pow_le_sum_choose m hm (ω (p - 1))) (Nat.cast_nonneg p)
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((1 + (ω (p - 1) : ℝ)) ^ m) / (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          A * ∑ j ∈ range (m + 1), ((ω (p - 1)).choose j : ℝ) / (p : ℝ) := Finset.sum_le_sum hpt
    _ = A * ∑ j ∈ (range (m + 1)).attach,
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose j.1 : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact (Finset.sum_attach (range (m + 1)) fun j ↦
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((ω (p - 1)).choose j : ℝ) / (p : ℝ)).symm
    _ ≤ A * ∑ j ∈ (range (m + 1)).attach, Cfun j.1 j.2 * (Real.iterLog 2 x) ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hA.le
          have hj_le : j.1 + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp j.2))
          exact (hx j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl2 hj_le)
            (hCpos j.1 j.2).le)
    _ = (A * ∑ j ∈ (range (m + 1)).attach, Cfun j.1 j.2) * (Real.iterLog 2 x) ^ (m + 1) := by
          rw [← Finset.sum_mul]; ring
    _ ≤ Ctot * (Real.iterLog 2 x) ^ (m + 1) := by
          gcongr; dsimp [Ctot]; linarith

end ArithmeticFunction

namespace ProbabilityTheory
open ArithmeticFunction

private lemma prime_dvd_finset_prod_iff {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ ∏ p ∈ s, f p ↔ ∃ p ∈ s, q ∣ f p := by
  induction s using Finset.induction_on with
  | empty => simp [hq.ne_one]
  | @insert a s has ih => rw [Finset.prod_insert has, hq.dvd_mul, ih]; simp [mem_insert]

private lemma cardDistinctFactors_totient_le {n : ℕ} (hn : 1 ≤ n) :
    (ω n.totient : ℝ) ≤ ∑ p ∈ n.primeFactors, (1 + (ω (p - 1) : ℝ)) := by
  have hsub : n.totient.primeFactors ⊆
      n.primeFactors.biUnion (fun p ↦ insert p (p - 1).primeFactors) := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n.totient := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.totient_eq_div_primeFactors_mul] at hq_dvd
    rcases hq_pr.dvd_mul.mp hq_dvd with hq_div | hq_prod
    · have hq_dvd_n : q ∣ n := hq_div.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd n))
      exact mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, by omega⟩,
        mem_insert_self q _⟩
    · obtain ⟨p, hp, hq_p1⟩ := (prime_dvd_finset_prod_iff hq_pr _ _).mp hq_prod
      have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt).ne'
      exact mem_biUnion.mpr
        ⟨p, hp, mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_p1, hp1_ne⟩)⟩
  have hcard : ω n.totient ≤ ∑ p ∈ n.primeFactors, (1 + ω (p - 1)) := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    calc n.totient.primeFactors.card
        ≤ (n.primeFactors.biUnion (fun p ↦ insert p (p - 1).primeFactors)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ p ∈ n.primeFactors, (insert p (p - 1).primeFactors).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ n.primeFactors, (1 + ω (p - 1)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
            exact (Finset.card_insert_le p _).trans (by omega)
  exact_mod_cast hcard

private def canonTuple {P : Finset ℕ} (f : Fin 4 → P) : Fin 4 → Fin 4 :=
  fun i ↦ (Finset.univ.filter fun j ↦ f j = f i).min' ⟨i, by simp⟩

private lemma canonTuple_apply_eq {P : Finset ℕ} (f : Fin 4 → P) (i : Fin 4) :
    f (canonTuple f i) = f i :=
  (mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j ↦ f j = f i) ⟨i, by simp⟩)).2

private lemma canonTuple_eq_iff {P : Finset ℕ} (f : Fin 4 → P) (i j : Fin 4) :
    canonTuple f i = canonTuple f j ↔ f i = f j :=
  ⟨fun h ↦ by rw [← canonTuple_apply_eq f i, ← canonTuple_apply_eq f j, h],
   fun h ↦ by simp only [canonTuple]; congr 2; ext k; simp [h]⟩

private lemma prod_primes_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {n : ℕ} :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have ha : a.Prime := hs a (mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
      rw [Finset.prod_insert has]
      refine ⟨fun h p hp ↦ ?_, fun h ↦ ?_⟩
      · rcases mem_insert.mp hp with rfl | hp'
        · exact (dvd_mul_right p _).trans h
        · exact (ih hs').mp ((dvd_mul_left _ a).trans h) p hp'
      · have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
          (Nat.coprime_primes ha (hs' p hp)).mpr (fun heq ↦ has (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self a s))
          ((ih hs').mpr fun p hp ↦ h p (mem_insert_of_mem hp))

private lemma sum_if_prod_dvd_eq_pow_four (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then b p else 0) ^ 4 = ∑ f : Fin 4 → P,
      if (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p) ∣ n then
        ∏ i : Fin 4, b (f i).1
      else 0 := by
  classical
  rw [← Finset.sum_attach (s := P)]
  have hF_coe : (∑ p : P, if p.1 ∣ n then b p.1 else 0) =
      ∑ p ∈ P.attach, if p.1 ∣ n then b p.1 else 0 := rfl
  rw [← hF_coe, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hs_pr : ∀ p ∈ Finset.univ.image (fun i ↦ (f i).1), p.Prime := fun p hp ↦ by
    rcases mem_image.mp hp with ⟨i, _, rfl⟩; exact hP _ (f i).2
  have hdvd_iff : (∀ i : Fin 4, (f i).1 ∣ n) ↔
      (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p) ∣ n := by
    rw [prod_primes_dvd_iff hs_pr]
    exact ⟨fun h p hp ↦ by rcases mem_image.mp hp with ⟨i, _, rfl⟩; exact h i,
      fun h i ↦ h _ (mem_image_of_mem _ (mem_univ i))⟩
  split_ifs with h
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ite_eq_left_iff.mpr fun hni ↦ absurd (hdvd_iff.mpr h i) hni
  · have hnot : ¬ ∀ i : Fin 4, (f i).1 ∣ n := fun hall ↦ h (hdvd_iff.mp hall)
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (mem_univ i₀) (ite_eq_right_iff.mpr fun hd ↦ absurd hd hi₀)

private lemma sum_canonTuple_le (P : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (M L : ℝ) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L)
    (hm_ev : ∀ m ∈ Icc 1 4, ∑ p ∈ P, (b p) ^ m / (p : ℝ) ≤ M * L ^ (m + 1)) :
    (∑ f : Fin 4 → P,
        (∏ i : Fin 4, b (f i).1) / (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ))) ≤
      256 * M ^ 4 * L ^ 8 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun f : Fin 4 → P ↦ canonTuple f) (fun _ _ ↦ mem_univ _)]
  have hcard_g : (Finset.univ : Finset (Fin 4 → Fin 4)).card = 256 := by simp
  have hterm_g : ∀ g ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
      (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g),
        (∏ i : Fin 4, b (f i).1) / (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ))) ≤
        M ^ 4 * L ^ 8 := by
    intro g _
    by_cases hemp : (Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g)).Nonempty
    · let I_g : Finset (Fin 4) := Finset.univ.image g
      let m_g : Fin 4 → ℕ := fun r ↦ (Finset.univ.filter fun i ↦ g i = r).card
      have hm_pos : ∀ r ∈ I_g, 1 ≤ m_g r := fun r hr ↦ by
        rcases mem_image.mp hr with ⟨i, _, rfl⟩
        exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
      have hm_le4 : ∀ r ∈ I_g, m_g r ≤ 4 := fun r _ ↦
        (Finset.card_filter_le _ _).trans (by simp)
      have hm_sum : ∑ r ∈ I_g, m_g r = 4 := by
        dsimp [m_g]; rw [← Finset.card_biUnion]
        · have hbi : I_g.biUnion (fun r ↦ Finset.univ.filter fun i ↦ g i = r) = Finset.univ := by
            ext i; simp [I_g]
          rw [hbi]; simp
        · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_filter]
          intro i _ h1 h2; exact hne (h1.symm.trans h2)
      have hI_card : I_g.card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
      have hrewrite : ∀ f ∈ Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g),
          (∏ i : Fin 4, b (f i).1) / (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)) =
            ∏ r : I_g, (b (f r.1).1) ^ (m_g r.1) / ((f r.1).1 : ℝ) := by
        intro f hf
        have hfg : canonTuple f = g := (mem_filter.mp hf).2
        have himg : Finset.univ.image (fun i ↦ (f i).1) = I_g.image (fun r ↦ (f r).1) := by
          ext p; simp only [mem_image, mem_univ, true_and, I_g]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨g i, ⟨i, rfl⟩, by
            rw [← hfg, congrArg Subtype.val (canonTuple_apply_eq f i), hi]⟩,
            fun ⟨_, ⟨i, rfl⟩, hr⟩ ↦ ⟨g i, hr⟩⟩
        have hinj : Set.InjOn (fun r ↦ (f r).1) I_g := fun r₁ hr₁ r₂ hr₂ hpeq ↦ by
          rcases mem_image.mp hr₁ with ⟨i₁, _, rfl⟩
          rcases mem_image.mp hr₂ with ⟨i₂, _, rfl⟩
          have h1 := canonTuple_apply_eq f i₁; have h2 := canonTuple_apply_eq f i₂
          rw [hfg] at h1 h2
          exact hfg ▸ (canonTuple_eq_iff f i₁ i₂).mpr (Subtype.ext (by
            rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]; exact hpeq))
        have hden : (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)) =
            ∏ r : I_g, ((f r.1).1 : ℝ) := by
          rw [himg, Finset.prod_image hinj, ← Finset.prod_coe_sort I_g (fun r ↦ ((f r).1 : ℝ))]
        have hnum : (∏ i : Fin 4, b (f i).1) = ∏ r : I_g, (b (f r.1).1) ^ (m_g r.1) := by
          rw [Finset.prod_coe_sort I_g (fun r ↦ (b (f r).1) ^ (m_g r)),
            ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := I_g) (g := g)
              (fun i _ ↦ mem_image_of_mem g (mem_univ i))]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hfib : ∀ i ∈ Finset.univ.filter (fun i ↦ g i = r), b (f i).1 = b (f r).1 :=
            fun i hi ↦ by
              have hgi : g i = r := (mem_filter.mp hi).2
              rw [← hgi, ← hfg]
              exact congrArg (fun q : P ↦ b q.1) (canonTuple_apply_eq f i).symm
          rw [Finset.prod_congr rfl hfib, Finset.prod_const]
        rw [hnum, hden, ← Finset.prod_div_distrib]
      rw [Finset.sum_congr rfl hrewrite]
      have hinj_Phi : Set.InjOn (fun (f : Fin 4 → P) (r : I_g) ↦ f r.1)
          (Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g) : Set (Fin 4 → P)) := by
        intro f₁ hf₁ f₂ hf₂ heq; funext i
        have hg₁ : canonTuple f₁ = g := (mem_filter.mp hf₁).2
        have hg₂ : canonTuple f₂ = g := (mem_filter.mp hf₂).2
        have h1 := canonTuple_apply_eq f₁ i; have h2 := canonTuple_apply_eq f₂ i
        rw [hg₁] at h1; rw [hg₂] at h2
        exact h1.symm.trans ((congr_fun heq ⟨g i, mem_image_of_mem g (mem_univ i)⟩).trans h2)
      have hle_prod_sum :
          (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g),
            ∏ r : I_g, (b (f r.1).1) ^ (m_g r.1) / ((f r.1).1 : ℝ)) ≤
            ∑ h : I_g → P, ∏ r : I_g, (b (h r).1) ^ (m_g r.1) / ((h r).1 : ℝ) := by
        rw [← Finset.sum_image (f := fun h : I_g → P ↦
          ∏ r : I_g, (b (h r).1) ^ (m_g r.1) / ((h r).1 : ℝ)) hinj_Phi]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ div_nonneg (pow_nonneg (hb _) _) (Nat.cast_nonneg _)
      have hprod_sum :
          (∑ h : I_g → P, ∏ r : I_g, (b (h r).1) ^ (m_g r.1) / ((h r).1 : ℝ)) =
            ∏ r : I_g, ∑ p ∈ P, (b p) ^ (m_g r.1) / (p : ℝ) := by
        rw [← Fintype.prod_sum (fun (r : I_g) (p : P) ↦ (b p.1) ^ (m_g r.1) / (p.1 : ℝ))]
        exact Finset.prod_congr rfl fun r _ ↦
          Finset.sum_coe_sort P (fun p ↦ (b p) ^ (m_g r.1) / (p : ℝ))
      have hprod_bd :
          (∏ r : I_g, ∑ p ∈ P, (b p) ^ (m_g r.1) / (p : ℝ)) ≤
            ∏ r : I_g, (M * L ^ (m_g r.1 + 1)) := by
        gcongr with r
        · exact fun _ _ ↦ Finset.sum_nonneg fun p _ ↦
            div_nonneg (pow_nonneg (hb p) _) (Nat.cast_nonneg p)
        · exact hm_ev (m_g r.1) (mem_Icc.mpr ⟨hm_pos r.1 r.2, hm_le4 r.1 r.2⟩)
      have hprod_simp :
          (∏ r : I_g, (M * L ^ (m_g r.1 + 1))) = M ^ I_g.card * L ^ (4 + I_g.card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.prod_pow_eq_pow_sum]
        congr 2
        rw [Finset.sum_coe_sort I_g (fun r ↦ m_g r + 1), Finset.sum_add_distrib, hm_sum,
          Finset.sum_const, smul_eq_mul, mul_one]
      have hpow_le : M ^ I_g.card * L ^ (4 + I_g.card) ≤ M ^ 4 * L ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ hM1 hI_card) (pow_le_pow_right₀ hL1 (by omega))
          (by positivity) (by positivity)
      exact hle_prod_sum.trans (hprod_sum.symm ▸ hprod_bd.trans (hprod_simp ▸ hpow_le))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]; positivity
  calc (∑ g : Fin 4 → Fin 4, ∑ f ∈ Finset.univ.filter (fun f : Fin 4 → P ↦ canonTuple f = g),
          (∏ i : Fin 4, b (f i).1) / (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)))
      ≤ ∑ _g ∈ (Finset.univ : Finset (Fin 4 → Fin 4)), M ^ 4 * L ^ 8 :=
        Finset.sum_le_sum hterm_g
    _ = 256 * M ^ 4 * L ^ 8 := by rw [Finset.sum_const, hcard_g, nsmul_eq_mul]; ring

/-- Fourth-moment bound (`lem:fourth`, second estimate):
$\mathbb{E}_x \omega(\varphi(n))^4 \ll (\log_2 x)^8$. -/
theorem integral_omega_totient_pow_four_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, ((ω n.totient : ℝ) ^ 4) ∂unifIntMeasure x ≤ C * (Real.iterLog 2 x) ^ 8 := by
  have hM : ∀ m ∈ Icc 1 4, ∃ Cm > 0, ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((1 + (ω (p - 1) : ℝ)) ^ m) / (p : ℝ) ≤
        Cm * (Real.iterLog 2 x) ^ (m + 1) :=
    fun m hm ↦ sum_primesLE_one_add_omega_pow_div_le m (mem_Icc.mp hm).1
  choose Cfun hCpos hCev using hM
  let M : ℝ := 1 + ∑ m ∈ (Icc 1 4).attach, Cfun m.1 m.2
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ m ∈ (Icc 1 4).attach, Cfun m.1 m.2 :=
      Finset.sum_nonneg fun m _ ↦ (hCpos m.1 m.2).le
    linarith
  refine ⟨2 * (256 * M ^ 4), by positivity, ?_⟩
  have hev_m : ∀ᶠ x : ℝ in atTop, ∀ m : Icc 1 4,
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((1 + (ω (p - 1) : ℝ)) ^ m.1) / (p : ℝ) ≤
        Cfun m.1 m.2 * (Real.iterLog 2 x) ^ (m.1 + 1) :=
    Filter.eventually_all.mpr fun m ↦ hCev m.1 m.2
  filter_upwards [eventually_ge_atTop (2 : ℝ), hev_m,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1] with x hx2 hm_ev hl2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by positivity
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
    rw [div_le_iff₀ hfl_pos]; linarith
  let P := Nat.primesLE ⌊x⌋₊
  let b : ℕ → ℝ := fun p ↦ 1 + (ω (p - 1) : ℝ)
  let F : ℕ → ℝ := fun n ↦ ∑ p ∈ P, if p ∣ n then b p else 0
  have hF_eq : ∀ n ∈ Icc 1 ⌊x⌋₊, (∑ p ∈ n.primeFactors, b p) = F n := fun n hn ↦ by
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ ⌊x⌋₊ := (mem_Icc.mp hn).2
    dsimp [F]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; rw [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun hp ↦ ⟨⟨(Nat.le_of_dvd hn_pos hp.2.1).trans hn_le, hp.1⟩, hp.2.1⟩,
      fun ⟨⟨_, hpr⟩, hdvd⟩ ↦ ⟨hpr, hdvd, hn_pos.ne'⟩⟩
  have hint_le : ∫ n, ((ω n.totient : ℝ) ^ 4) ∂unifIntMeasure x ≤
      (∑ n ∈ Icc 1 ⌊x⌋₊, (F n) ^ 4) / (⌊x⌋₊ : ℝ) := by
    rw [integral_unifIntMeasure hx1]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_) hfl_pos.le
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((cardDistinctFactors_totient_le (mem_Icc.mp hn).1).trans_eq (hF_eq n hn)) 4
  have hsum_F4 : (∑ n ∈ Icc 1 ⌊x⌋₊, (F n) ^ 4) / (⌊x⌋₊ : ℝ) ≤
      2 * ∑ f : Fin 4 → P,
        (∏ i : Fin 4, b (f i).1) / (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)) := by
    have hP_pr : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
    have hpow4 : ∀ n : ℕ, (F n) ^ 4 = ∑ f : Fin 4 → P,
        if (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p) ∣ n then
          ∏ i : Fin 4, b (f i).1
        else 0 := fun n ↦ sum_if_prod_dvd_eq_pow_four P hP_pr b n
    simp_rw [hpow4]
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    have hfl : (∑ n ∈ Icc 1 ⌊x⌋₊,
        if (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p) ∣ n then
          ∏ i : Fin 4, b (f i).1
        else 0) =
        (((Icc 1 ⌊x⌋₊).filter
          (fun n ↦ (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p) ∣ n)).card : ℝ) *
          ∏ i : Fin 4, b (f i).1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfl]
    let d := ∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), p
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ by
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact (Nat.mem_primesLE.mp (f i).2).2.pos)
    have hcard := Nat.card_filter_dvd_Icc_le hd_pos hx0
    have hprod_b : 0 ≤ ∏ i : Fin 4, b (f i).1 := Finset.prod_nonneg fun i _ ↦ by positivity
    have hd_cast : ((d : ℕ) : ℝ) = ∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ) := by
      dsimp [d]; rw [Nat.cast_prod]
    calc (((Icc 1 ⌊x⌋₊).filter (fun n ↦ d ∣ n)).card : ℝ) * (∏ i : Fin 4, b (f i).1) / (⌊x⌋₊ : ℝ)
        ≤ (x / (d : ℝ)) * (∏ i : Fin 4, b (f i).1) / (⌊x⌋₊ : ℝ) := by gcongr
      _ = (x / (⌊x⌋₊ : ℝ)) * ((∏ i : Fin 4, b (f i).1) / (d : ℝ)) := by ring
      _ ≤ 2 * ((∏ i : Fin 4, b (f i).1) / (d : ℝ)) := by gcongr
      _ = 2 * ((∏ i : Fin 4, b (f i).1) /
            ∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)) := by rw [hd_cast]
  have hm_bd : ∀ m ∈ Icc 1 4, ∑ p ∈ P, (b p) ^ m / (p : ℝ) ≤ M * (Real.iterLog 2 x) ^ (m + 1) :=
    fun m hm ↦ by
      have hcm := hm_ev ⟨m, hm⟩
      have hcm_le : Cfun m hm ≤ M := by
        have h1 := Finset.single_le_sum (f := fun m' : Icc 1 4 ↦ Cfun m'.1 m'.2)
          (fun m' _ ↦ (hCpos m'.1 m'.2).le) (mem_attach _ ⟨m, hm⟩)
        linarith
      exact hcm.trans (mul_le_mul_of_nonneg_right hcm_le (by positivity))
  have hsum_canon :=
    sum_canonTuple_le P b (fun _ ↦ by positivity) M (Real.iterLog 2 x) hM1 hl2 hm_bd
  calc ∫ n, ((ω n.totient : ℝ) ^ 4) ∂unifIntMeasure x
      ≤ (∑ n ∈ Icc 1 ⌊x⌋₊, (F n) ^ 4) / (⌊x⌋₊ : ℝ) := hint_le
    _ ≤ 2 * ∑ f : Fin 4 → P,
          (∏ i : Fin 4, b (f i).1) /
            (∏ p ∈ Finset.univ.image (fun i ↦ (f i).1), (p : ℝ)) := hsum_F4
    _ ≤ 2 * (256 * M ^ 4 * (Real.iterLog 2 x) ^ 8) := by gcongr
    _ = 2 * (256 * M ^ 4) * (Real.iterLog 2 x) ^ 8 := by ring

end ProbabilityTheory

end
