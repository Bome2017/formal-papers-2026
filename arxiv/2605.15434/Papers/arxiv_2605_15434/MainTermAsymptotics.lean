module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Defs
public import Papers.arxiv_2605_15434.ProgressionSetup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Additive-Type Main-Term Asymptotics

This module formalizes the continuous-kernel approximation, Möbius-inversion identity,
discrete-to-integral comparison, Archimedean density rescaling, and asymptotic main-term
formula for additive-type ($a x + b y = h$) positive integer solutions in $\{1, \dots, N\}^4$
for Chapman and Mudgal's paper *Counting solutions to the quadratic determinant equation*
(`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- **Additive continuous kernel and Möbius inversion**: `addUpperVShift`, `addLowerUShift`,
  `addKernelF`, `addKernelF_nonneg`, `addKernelF_le_div_max`, `addKernelF_mul_left`,
  `addMainTerm_eq_sum_moebius`, and `addIntegralS`.
- **Additive main-term asymptotics**: `sum_integral_abs_addKernelF_sub_le`,
  `abs_addMainTerm_sub_sum_addIntegralS_le`, `abs_addIntegralS_sub_le`, and
  `abs_addSolCount_sub_main_add_error_le`.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`), Section 3 (`\eqref{eqn3.5}`, `\ref{lem3.1}`, `\eqref{eqn3.6}`,
`\ref{lem3.2}`, `\ref{prop3.3}`).
-/

public section

namespace Papers.arxiv_2605_15434

open MeasureTheory Set
open scoped BigOperators

/-! ### Elementary Logarithmic, Divisor, Möbius, and Integral Helpers -/

private lemma half_le_log_nat {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  exact (by linarith : (1 : ℝ) / 2 ≤ Real.log 2).trans
    (Real.log_le_log two_pos (by exact_mod_cast hN))

private lemma log_nat_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  lt_of_lt_of_le (by norm_num) (half_le_log_nat hN)

private lemma one_le_two_mul_log_nat {N : ℕ} (hN : 2 ≤ N) : 1 ≤ 2 * Real.log (N : ℝ) := by
  linarith [half_le_log_nat hN]

private lemma sum_Icc_inv_le_three_mul_log {N M : ℕ} (hN : 2 ≤ N) (hM : M ≤ N) :
    ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (log_nat_pos hN).le
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hlogM : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hM1) (by exact_mod_cast hM)
    have hharm : ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) ≤ Real.log (M : ℝ) + 1 := by
      simpa only [one_div] using Nat.sum_Icc_inv_le_log_add_one hM1
    linarith [one_le_two_mul_log_nat hN]

private lemma log_pow_le_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ m ≤ C * x ^ ε := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, zero_lt_one, fun x hx ↦ by rw [pow_zero, one_mul]; exact Real.one_le_rpow hx hε.le⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    set δ : ℝ := ε / (m : ℝ)
    have hδ_pos : 0 < δ := div_pos hε hm_pos
    refine ⟨(δ⁻¹) ^ m, by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hlog_δ : Real.log x ≤ δ⁻¹ * x ^ δ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
      rw [Real.log_rpow hx_pos] at h1
      exact (le_div_iff₀' hδ_pos).mpr (by linarith) |>.trans_eq (div_eq_inv_mul _ _)
    calc (Real.log x) ^ m ≤ (δ⁻¹ * x ^ δ) ^ m := pow_le_pow_left₀ (Real.log_nonneg hx) hlog_δ m
      _ = (δ⁻¹) ^ m * x ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ δ) m, ← Real.rpow_mul hx_pos.le,
            div_mul_cancel₀ ε hm_pos.ne']

private lemma card_divisors_mul_log_pow_le (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N h : ℕ}, 2 ≤ N → h ≤ 2 * N ^ 2 →
      (h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ m ≤ C * (N : ℝ) ^ (1 + ε) := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := log_pow_le_rpow m (by positivity : 0 < ε / 2)
  set C_div : ℝ := Nat.divisorRpowBoundConst (ε / 4) * (2 : ℝ) ^ (ε / 4)
  have hC_div_pos : 0 < C_div :=
    mul_pos (Nat.divisorRpowBoundConst_pos hε4) (Real.rpow_pos_of_pos two_pos _)
  refine ⟨C_div * C_log, mul_pos hC_div_pos hC_log_pos, fun {N h} hN hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | _
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
    have hrpow : (h : ℝ) ^ (ε / 4) ≤ (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
      calc (h : ℝ) ^ (ε / 4)
          ≤ (2 * (N : ℝ) ^ (2 : ℕ)) ^ (ε / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hh) hε4.le
        _ = (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
            rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hN_pos.le]
            congr 2; push_cast; ring
    have htau : (h.divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ (ε / 2) :=
      (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε4 h).trans
        ((mul_le_mul_of_nonneg_left hrpow (Nat.divisorRpowBoundConst_pos hε4).le).trans_eq
          (by dsimp [C_div]; ring))
    have hlog := hC_log (N : ℝ) hN1
    have hpow_eq : (N : ℝ) ^ (ε / 2) * (N : ℝ) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [show (N : ℝ) ^ (ε / 2) * (N : ℝ) * (N : ℝ) ^ (ε / 2) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    calc (h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ m
        ≤ (C_div * (N : ℝ) ^ (ε / 2)) * (N : ℝ) * (C_log * (N : ℝ) ^ (ε / 2)) := by gcongr
      _ = C_div * C_log * ((N : ℝ) ^ (ε / 2) * (N : ℝ) * (N : ℝ) ^ (ε / 2)) := by ring
      _ = C_div * C_log * (N : ℝ) ^ (1 + ε) := by rw [hpow_eq]

private lemma sum_Icc_if_dvd_eq {M k : ℕ} (hk : 1 ≤ k) (g : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 M, if k ∣ m then g m else 0) =
      ∑ q ∈ Finset.Icc 1 (M / k), g (k * q) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ ↦ m / k) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hk,
      Nat.div_le_div_right hm.1.2⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter] at hm₁ hm₂
    rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq]
  · intro q hq
    rw [Finset.mem_Icc] at hq
    exact ⟨k * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hk hq.1, (Nat.mul_le_mul_left k hq.2).trans (Nat.mul_div_le M k)⟩,
      dvd_mul_right k q⟩, Nat.mul_div_right q hk⟩
  · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]

private lemma sum_coprime_eq_sum_moebius_mul (M : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u), f u v) =
      ∑ k ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius k : ℝ) *
        ∑ u' ∈ Finset.Icc 1 (M / k), ∑ v' ∈ Finset.Icc 1 (M / k), f (k * u') (k * v') := by
  let moeb := ArithmeticFunction.moebius
  have hmoeb : ∀ n : ℕ, ∑ k ∈ n.divisors, (moeb k : ℝ) = if n = 1 then 1 else 0 := fun n ↦ by
    have h := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) n
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h1 : ∀ u ∈ Finset.Icc 1 M,
      ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u), f u v =
        ∑ k ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
          if k ∣ u ∧ k ∣ v then (moeb k : ℝ) * f u v else 0 := by
    intro u hu
    rw [Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huM⟩
    set g : ℕ := Nat.gcd u v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu1
    have hind : (if Nat.Coprime u v then f u v else 0) =
        (∑ k ∈ g.divisors, (moeb k : ℝ)) * f u v := by
      rw [hmoeb]
      by_cases hcop : Nat.Coprime u v
      · rw [ite_eq_left hcop, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mp hcop), one_mul]
      · rw [ite_eq_right hcop, ite_eq_right (mt Nat.coprime_iff_gcd_eq_one.mpr hcop), zero_mul]
    rw [hind, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨hkg, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hkg hg_pos,
      (Nat.le_of_dvd hu1 (hkg.trans (Nat.gcd_dvd_left u v))).trans huM⟩,
      hkg.trans (Nat.gcd_dvd_left u v), hkg.trans (Nat.gcd_dvd_right u v)⟩,
      fun ⟨_, hku, hkv⟩ ↦ ⟨Nat.dvd_gcd hku hkv, hg_pos.ne'⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hbij_v : ∀ u : ℕ,
      (∑ v ∈ Finset.Icc 1 M, if k ∣ u ∧ k ∣ v then (moeb k : ℝ) * f u v else 0) =
        if k ∣ u then (moeb k : ℝ) * ∑ v' ∈ Finset.Icc 1 (M / k), f u (k * v') else 0 := by
    intro u
    by_cases hku : k ∣ u
    · simp only [hku, true_and, ↓reduceIte, Finset.mul_sum]
      exact sum_Icc_if_dvd_eq hk1 (fun v ↦ (moeb k : ℝ) * f u v)
    · simp [hku]
  simp_rw [hbij_v]
  rw [sum_Icc_if_dvd_eq hk1 (fun u ↦ (moeb k : ℝ) * ∑ v' ∈ Finset.Icc 1 (M / k), f u (k * v')),
    Finset.mul_sum]

private lemma abs_sum_moebius_weighted_sub_le {N : ℕ} (hN : 2 ≤ N) {S D : Finset ℕ}
    (hDS : D ⊆ S) {A B : ℕ → ℕ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hAB : ∀ d ∈ D, ∀ k ∈ Finset.Icc 1 (N / d), |A d k - B d k| ≤ E) :
    |(∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * A d k) -
      (∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * B d k)| ≤
      3 * (S.card : ℝ) * Real.log (N : ℝ) * E := by
  rw [← Finset.sum_sub_distrib]
  have hd_bd : ∀ d ∈ D,
      |(∑ k ∈ Finset.Icc 1 (N / d), ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * A d k) -
        (∑ k ∈ Finset.Icc 1 (N / d), ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * B d k)| ≤
        3 * Real.log (N : ℝ) * E := by
    intro d hd
    rw [← Finset.sum_sub_distrib]
    have hk_bd : ∀ k ∈ Finset.Icc 1 (N / d),
        |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * A d k -
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * B d k| ≤ (1 / (k : ℝ)) * E := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hk_pos]
      exact mul_le_mul (div_le_div_of_nonneg_right hmu hk_pos.le) (hAB d hd k hk)
        (abs_nonneg _) (by positivity)
    calc |∑ k ∈ Finset.Icc 1 (N / d), _|
        ≤ ∑ k ∈ Finset.Icc 1 (N / d), (1 / (k : ℝ)) * E :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk_bd)
      _ = (∑ k ∈ Finset.Icc 1 (N / d), 1 / (k : ℝ)) * E := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * Real.log (N : ℝ)) * E :=
          mul_le_mul_of_nonneg_right (sum_Icc_inv_le_three_mul_log hN (Nat.div_le_self N d)) hE
  have h3E : 0 ≤ 3 * Real.log (N : ℝ) * E :=
    mul_nonneg (mul_nonneg (by norm_num) (log_nat_pos hN).le) hE
  calc |∑ d ∈ D, _|
      ≤ ∑ _d ∈ D, (3 * Real.log (N : ℝ) * E) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd_bd)
    _ = (D.card : ℝ) * (3 * Real.log (N : ℝ) * E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * (3 * Real.log (N : ℝ) * E) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hDS)) h3E
    _ = 3 * (S.card : ℝ) * Real.log (N : ℝ) * E := by ring

private lemma abs_max_zero_sub_max_zero_le (x y : ℝ) :
    |max 0 x - max 0 y| ≤ |x - y| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hxy : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
    have h1 : max 0 y ≤ max 0 x + |x - y| :=
      max_le (by positivity) (by linarith [le_max_right 0 x])
    linarith
  · have h1 : max 0 x ≤ max 0 y + |x - y| :=
      max_le (by positivity) (by linarith [le_max_right 0 y, le_abs_self (x - y)])
    linarith

private lemma intervalIntegrable_iterated_of_continuousOn {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {H : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry H) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∀ α ∈ Set.Icc a b, IntervalIntegrable (H α) volume c d) ∧
      IntervalIntegrable (fun α ↦ ∫ β in c..d, H α β) volume a b := by
  have hinner : ∀ α ∈ Set.Icc a b, IntervalIntegrable (H α) volume c d := fun α hα ↦
    ContinuousOn.intervalIntegrable_of_Icc hcd
      (hcont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun β hβ ↦ ⟨hα, hβ⟩)
  refine ⟨hinner, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsub : IntegrableOn (Function.uncurry H) (Set.Ioc a b ×ˢ Set.Ioc c d) volume :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod_eq : (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) =
      volume.restrict (Set.Ioc a b ×ˢ Set.Ioc c d) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have h1 : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by rwa [hprod_eq]
  have hint_left : Integrable (fun α ↦ ∫ β in Set.Ioc c d, H α β)
      (volume.restrict (Set.Ioc a b)) := h1.integral_prod_left
  simpa only [IntegrableOn, intervalIntegral.integral_of_le hcd] using hint_left

private lemma sum_Icc_integral_adjacent {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 1 ((M : ℝ) + 1)) :
    (∑ u ∈ Finset.Icc 1 M, ∫ α in (u : ℝ)..((u : ℝ) + 1), g α) =
      ∫ α in (1 : ℝ)..((M : ℝ) + 1), g α := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hint1 : IntervalIntegrable g volume 1 ((m : ℝ) + 1) := hg.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by push_cast; linarith)]
      exact Set.Icc_subset_Icc_right (by push_cast; linarith))
    have hint2 : IntervalIntegrable g volume ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 1) :=
      hg.mono_set (by
        rw [Set.uIcc_of_le (by push_cast; linarith), Set.uIcc_of_le (by push_cast; linarith)]
        exact Set.Icc_subset_Icc_left (by linarith))
    rw [Finset.sum_Icc_succ_top (by omega), ih hint1]
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegral.integral_add_adjacent_intervals hint1 hint2

private lemma abs_sum_sub_iterated_integral_le {N M : ℕ} {X : ℝ}
    (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMX : (M : ℝ) ≤ X)
    (hXM1 : X ≤ (M : ℝ) + 1) (hXN : X ≤ (N : ℝ)) {H : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry H)
      (Set.Icc 1 ((M : ℝ) + 1) ×ˢ Set.Icc 1 ((M : ℝ) + 1)))
    (hnn : ∀ α β : ℝ, 1 ≤ α → 1 ≤ β → 0 ≤ H α β)
    (hleα : ∀ α β : ℝ, 1 ≤ α → 1 ≤ β → H α β ≤ (N : ℝ) / α)
    (hleβ : ∀ α β : ℝ, 1 ≤ α → 1 ≤ β → H α β ≤ (N : ℝ) / β) :
    |(∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M, H u v) -
        ∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..X, H α β| ≤
      3 * (N : ℝ) * Real.log (N : ℝ) +
        ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
          ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1),
            |H u v - H α β| := by
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h1X : (1 : ℝ) ≤ X := h1M.trans hMX
  have h1M1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  obtain ⟨hinner_all, houter_all⟩ :=
    intervalIntegrable_iterated_of_continuousOn h1M1 h1M1 hcont
  have hsub_cell : ∀ {u : ℕ}, u ∈ Finset.Icc 1 M →
      Set.Icc (u : ℝ) ((u : ℝ) + 1) ⊆ Set.Icc 1 ((M : ℝ) + 1) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huM⟩
    exact Set.Icc_subset_Icc (by exact_mod_cast hu1)
      (by linarith [show (u : ℝ) ≤ M by exact_mod_cast huM])
  have hgrid : (∫ α in (1 : ℝ)..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) =
      ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
        ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1), H α β := by
    rw [← sum_Icc_integral_adjacent hM1 houter_all]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hcongr_u :
        (∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) =
          ∫ α in (u : ℝ)..((u : ℝ) + 1),
            ∑ v ∈ Finset.Icc 1 M, ∫ β in (v : ℝ)..((v : ℝ) + 1), H α β := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hα
      exact (sum_Icc_integral_adjacent hM1 (hinner_all α (hsub_cell hu hα))).symm
    rw [hcongr_u, intervalIntegral.integral_finsetSum]
    intro v hv
    exact (intervalIntegrable_iterated_of_continuousOn (by linarith) (by linarith)
      (hcont.mono (Set.prod_mono (hsub_cell hu) (hsub_cell hv)))).2
  have hsum_diff :
      |(∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M, H u v) -
          ∫ α in (1 : ℝ)..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β| ≤
        ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
          ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1),
            |H u v - H α β| := by
    rw [hgrid, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
    have hcont_uv : ContinuousOn (Function.uncurry H)
        (Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1)) :=
      hcont.mono (Set.prod_mono (hsub_cell hu) (hsub_cell hv))
    obtain ⟨hinner_uv, houter_uv⟩ :=
      intervalIntegrable_iterated_of_continuousOn (by linarith) (by linarith) hcont_uv
    have hrew : H u v - (∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1), H α β) =
        ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1), (H u v - H α β) := by
      conv_lhs => rw [show H u v =
        ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ _β in (v : ℝ)..((v : ℝ) + 1), H u v by
          simp [intervalIntegral.integral_const]]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const houter_uv]
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hα
      exact (intervalIntegral.integral_sub intervalIntegrable_const (hinner_uv α hα)).symm
    rw [hrew]
    have hnorm1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (a := (u : ℝ)) (b := (u : ℝ) + 1)
      (f := fun α ↦ ∫ β in (v : ℝ)..((v : ℝ) + 1), (H u v - H α β)) (by linarith)
    rw [Real.norm_eq_abs] at hnorm1
    have hcont_sub : ContinuousOn (Function.uncurry fun α β ↦ H u v - H α β)
        (Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1)) :=
      continuousOn_const.sub hcont_uv
    have hcont_abs : ContinuousOn (Function.uncurry fun α β ↦ |H u v - H α β|)
        (Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1)) := hcont_sub.abs
    obtain ⟨_, houter_abs⟩ :=
      intervalIntegrable_iterated_of_continuousOn (by linarith) (by linarith) hcont_abs
    have houter_norm :=
      (intervalIntegrable_iterated_of_continuousOn (by linarith) (by linarith) hcont_sub).2.norm
    refine hnorm1.trans (intervalIntegral.integral_mono_on (by linarith) houter_norm houter_abs
      fun α _ ↦ ?_)
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun β ↦ H u v - H α β) (by linarith)
  obtain ⟨hinner_1X, houter_1X⟩ := intervalIntegrable_iterated_of_continuousOn h1X h1X
    (hcont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hXM1) (Set.Icc_subset_Icc_right hXM1)))
  obtain ⟨_, houter_1X_XM1⟩ := intervalIntegrable_iterated_of_continuousOn h1X hXM1
    (hcont.mono (Set.prod_mono (Set.Icc_subset_Icc_right hXM1) (Set.Icc_subset_Icc_left h1X)))
  have houter_1X_all : IntervalIntegrable (fun α ↦ ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β)
      volume 1 X := houter_all.mono_set (by
    rw [Set.uIcc_of_le h1X, Set.uIcc_of_le h1M1]; exact Set.Icc_subset_Icc_right hXM1)
  have houter_XM1_all : IntervalIntegrable (fun α ↦ ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β)
      volume X ((M : ℝ) + 1) := houter_all.mono_set (by
    rw [Set.uIcc_of_le hXM1, Set.uIcc_of_le h1M1]; exact Set.Icc_subset_Icc_left h1X)
  have hsplit_outer :
      (∫ α in (1 : ℝ)..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) -
          (∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..X, H α β) =
        (∫ α in (1 : ℝ)..X, ∫ β in X..((M : ℝ) + 1), H α β) +
          (∫ α in X..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals houter_1X_all houter_XM1_all]
    have hsplit_inner :
        (∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) =
          (∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..X, H α β) +
            (∫ α in (1 : ℝ)..X, ∫ β in X..((M : ℝ) + 1), H α β) := by
      rw [← intervalIntegral.integral_add houter_1X houter_1X_XM1]
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le h1X] at hα
      have hint_b : IntervalIntegrable (H α) volume X ((M : ℝ) + 1) :=
        (hinner_all α ⟨hα.1, hα.2.trans hXM1⟩).mono_set (by
          rw [Set.uIcc_of_le hXM1, Set.uIcc_of_le h1M1]; exact Set.Icc_subset_Icc_left h1X)
      exact (intervalIntegral.integral_add_adjacent_intervals (hinner_1X α hα) hint_b).symm
    rw [hsplit_inner]; ring
  have hstrip1_nn : 0 ≤ ∫ α in (1 : ℝ)..X, ∫ β in X..((M : ℝ) + 1), H α β :=
    intervalIntegral.integral_nonneg h1X fun α hα ↦
      intervalIntegral.integral_nonneg hXM1 fun β hβ ↦ hnn α β hα.1 (h1X.trans hβ.1)
  have hstrip2_nn : 0 ≤ ∫ α in X..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β :=
    intervalIntegral.integral_nonneg hXM1 fun α hα ↦
      intervalIntegral.integral_nonneg h1M1 fun β hβ ↦ hnn α β (h1X.trans hα.1) hβ.1
  have hstrip1_le :
      (∫ α in (1 : ℝ)..X, ∫ β in X..((M : ℝ) + 1), H α β) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have hinv_int : IntervalIntegrable (fun α : ℝ ↦ (N : ℝ) * (1 / α)) volume 1 X :=
      (intervalIntegral.intervalIntegrable_one_div
        (fun α hα ↦ by rw [Set.uIcc_of_le h1X] at hα; exact (zero_lt_one.trans_le hα.1).ne')
        continuousOn_id).const_mul (N : ℝ)
    have hpt : ∀ α ∈ Set.Icc 1 X,
        (∫ β in X..((M : ℝ) + 1), H α β) ≤ (N : ℝ) * (1 / α) := by
      intro α hα
      have hint_b : IntervalIntegrable (H α) volume X ((M : ℝ) + 1) :=
        (hinner_all α ⟨hα.1, hα.2.trans hXM1⟩).mono_set (by
          rw [Set.uIcc_of_le hXM1, Set.uIcc_of_le h1M1]; exact Set.Icc_subset_Icc_left h1X)
      have h1 := intervalIntegral.integral_mono_on hXM1 hint_b intervalIntegrable_const
        fun β hβ ↦ hleα α β hα.1 (h1X.trans hβ.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) + 1 - X ≤ 1)
        (div_nonneg (Nat.cast_nonneg N) (by linarith [hα.1]))).trans_eq (by ring))
    calc (∫ α in (1 : ℝ)..X, ∫ β in X..((M : ℝ) + 1), H α β)
        ≤ ∫ α in (1 : ℝ)..X, (N : ℝ) * (1 / α) :=
          intervalIntegral.integral_mono_on h1X houter_1X_XM1 hinv_int hpt
      _ = (N : ℝ) * Real.log X := by
          rw [intervalIntegral.integral_const_mul,
            integral_one_div_of_pos zero_lt_one (zero_lt_one.trans_le h1X), div_one]
      _ ≤ (N : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le h1X) hXN)
            (Nat.cast_nonneg N)
  have hstrip2_le :
      (∫ α in X..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) ≤
        2 * (N : ℝ) * Real.log (N : ℝ) := by
    have hinv_int : IntervalIntegrable (fun β : ℝ ↦ (N : ℝ) * (1 / β)) volume 1 ((M : ℝ) + 1) :=
      (intervalIntegral.intervalIntegrable_one_div
        (fun β hβ ↦ by rw [Set.uIcc_of_le h1M1] at hβ; exact (zero_lt_one.trans_le hβ.1).ne')
        continuousOn_id).const_mul (N : ℝ)
    have hpt : ∀ α ∈ Set.Icc X ((M : ℝ) + 1),
        (∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
      intro α hα
      have h1 := intervalIntegral.integral_mono_on h1M1
        (hinner_all α ⟨h1X.trans hα.1, hα.2⟩) hinv_int
        fun β hβ ↦ (hleβ α β (h1X.trans hα.1) hβ.1).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul,
        integral_one_div_of_pos zero_lt_one (zero_lt_one.trans_le h1M1), div_one] at h1
      have hM1_le : (M : ℝ) + 1 ≤ (N : ℝ) ^ (2 : ℕ) := by
        nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
      have hlog_le : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log (by linarith) hM1_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
      exact h1.trans ((mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg N)).trans_eq (by ring))
    have h2 := intervalIntegral.integral_mono_on hXM1 houter_XM1_all intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) + 1 - X ≤ 1)
      (mul_nonneg (by positivity) (log_nat_pos hN).le)).trans_eq (one_mul _))
  have hbd_diff :
      |(∫ α in (1 : ℝ)..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β) -
          (∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..X, H α β)| ≤
        3 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [hsplit_outer, abs_of_nonneg (add_nonneg hstrip1_nn hstrip2_nn)]; linarith
  linarith [abs_sub_le (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M, H u v)
    (∫ α in (1 : ℝ)..((M : ℝ) + 1), ∫ β in (1 : ℝ)..((M : ℝ) + 1), H α β)
    (∫ α in (1 : ℝ)..X, ∫ β in (1 : ℝ)..X, H α β)]

private lemma integrableOn_min_div_mul {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun β : ℝ ↦ min α β / (α * β)) (Set.Ioo (0 : ℝ) 1) volume ∧
      (∫ β in Set.Ioo (0 : ℝ) 1, min α β / (α * β)) = 1 - Real.log α := by
  rcases hα with ⟨hα0, hα1⟩
  have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) α ∪ Set.Ioo α 1 := by
    ext β; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt β α).imp (fun hle ↦ ⟨h0, hle⟩) (fun hgt ↦ ⟨hgt, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, hle⟩ ↦ ⟨h0, hle.trans_lt hα1⟩)
        (fun ⟨hgt, h1⟩ ↦ ⟨hα0.trans hgt, h1⟩)⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) α) (Set.Ioo α 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have heq1 : Set.EqOn (fun β : ℝ ↦ min α β / (α * β)) (fun _ ↦ 1 / α) (Set.Ioc (0 : ℝ) α) := by
    intro β hβ; dsimp only; rw [min_eq_right hβ.2]; field_simp [hα0.ne', hβ.1.ne']
  have heq2 : Set.EqOn (fun β : ℝ ↦ min α β / (α * β)) (fun β ↦ 1 / β) (Set.Ioo α 1) := by
    intro β hβ; dsimp only; rw [min_eq_left hβ.1.le]; field_simp [hα0.ne', (hα0.trans hβ.1).ne']
  have hint1 : IntegrableOn (fun β : ℝ ↦ min α β / (α * β)) (Set.Ioc (0 : ℝ) α) volume :=
    (integrableOn_const (by simp)).congr_fun heq1.symm measurableSet_Ioc
  have hint2 : IntegrableOn (fun β : ℝ ↦ min α β / (α * β)) (Set.Ioo α 1) volume := by
    have hinv : IntervalIntegrable (fun β : ℝ ↦ 1 / β) volume α 1 :=
      intervalIntegral.intervalIntegrable_one_div
        (fun β hβ ↦ by rw [Set.uIcc_of_le hα1.le] at hβ; exact (hα0.trans_le hβ.1).ne')
        continuousOn_id
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hα1.le).mp hinv).mono_set
      Set.Ioo_subset_Ioc_self).congr_fun heq2.symm measurableSet_Ioo
  have hval1 : (∫ β in Set.Ioc (0 : ℝ) α, min α β / (α * β)) = 1 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq1,
      ← intervalIntegral.integral_of_le hα0.le, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    field_simp [hα0.ne']
  have hval2 : (∫ β in Set.Ioo α 1, min α β / (α * β)) = -Real.log α := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq2,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hα1.le, integral_one_div_of_pos hα0 zero_lt_one,
      Real.log_div one_ne_zero hα0.ne', Real.log_one, zero_sub]
  rw [hunion]
  exact ⟨hint1.union hint2, by
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hint1 hint2, hval1, hval2]; ring⟩

private lemma iterated_Ioo_bounds_and_trunc {g : ℝ → ℝ → ℝ}
    (hmeas : StronglyMeasurable (Function.uncurry g))
    (hcont_β : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (g α) (Set.Ioo (0 : ℝ) 1))
    (hnn : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g α β)
    (hle : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, g α β ≤ min α β / (α * β)) :
    (0 ≤ ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, g α β) ∧
      ((∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, g α β) ≤ 2) ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        |(∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, g α β) -
            (∫ α in Set.Ioo η 1, ∫ β in Set.Ioo η 1, g α β)| ≤
          2 * η * (1 - Real.log η) := by
  let G : ℝ → ℝ := fun α ↦ ∫ β in Set.Ioo (0 : ℝ) 1, g α β
  have hG_meas : StronglyMeasurable G := hmeas.integral_prod_right
  have hinner_int : ∀ α ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (g α) (Set.Ioo (0 : ℝ) 1) volume := by
    intro α hα
    refine (integrableOn_min_div_mul hα).1.mono'
      ((hcont_β α hα).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn α hα β hβ)]; exact hle α hα β hβ
  have hG_nn : ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ G α := fun α hα ↦
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo (hnn α hα)
  have hG_le : ∀ α ∈ Set.Ioo (0 : ℝ) 1, G α ≤ 1 - Real.log α := fun α hα ↦
    (MeasureTheory.setIntegral_mono_on (hinner_int α hα) (integrableOn_min_div_mul hα).1
      measurableSet_Ioo (hle α hα)).trans_eq (integrableOn_min_div_mul hα).2
  have hmaj_ivl : ∀ b : ℝ,
      IntervalIntegrable (fun α : ℝ ↦ 1 - Real.log α) volume 0 b ∧
        (∫ α in (0 : ℝ)..b, (1 - Real.log α)) = 2 * b - b * Real.log b := fun b ↦
    ⟨intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log', by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const,
        integral_log_from_zero, smul_eq_mul]; ring⟩
  have hmaj_ioo : IntegrableOn (fun α : ℝ ↦ 1 - Real.log α) (Set.Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hmaj_ivl 1).1).mono_set Set.Ioo_subset_Ioc_self
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) 1) volume := by
    refine hmaj_ioo.mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn α hα)]; exact hG_le α hα
  have htot_le : (∫ α in Set.Ioo (0 : ℝ) 1, G α) ≤ 2 := by
    calc (∫ α in Set.Ioo (0 : ℝ) 1, G α)
        ≤ ∫ α in Set.Ioo (0 : ℝ) 1, (1 - Real.log α) :=
          MeasureTheory.setIntegral_mono_on hG_int hmaj_ioo measurableSet_Ioo hG_le
      _ = ∫ α in (0 : ℝ)..1, (1 - Real.log α) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one]
      _ = 2 := by rw [(hmaj_ivl 1).2, Real.log_one]; ring
  refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioo hG_nn, htot_le, fun {η} hη0 hη1 ↦ ?_⟩
  let Gη : ℝ → ℝ := fun α ↦ ∫ β in Set.Ioo η 1, g α β
  have hGη_meas : StronglyMeasurable Gη := hmeas.integral_prod_right
  have hGη_nn : ∀ α ∈ Set.Ioo η 1, 0 ≤ Gη α := fun α hα ↦
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun β hβ ↦
      hnn α ⟨hη0.trans hα.1, hα.2⟩ β ⟨hη0.trans hβ.1, hβ.2⟩
  have hGη_le_G : ∀ α ∈ Set.Ioo η 1, Gη α ≤ G α := by
    intro α hα
    have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη0.trans hα.1, hα.2⟩
    refine MeasureTheory.setIntegral_mono_set (hinner_int α hα') ?_
      (Filter.Eventually.of_forall fun β hβ ↦ ⟨hη0.trans hβ.1, hβ.2⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ; exact hnn α hα' β hβ
  have hG_int_η : IntegrableOn G (Set.Ioo η 1) volume :=
    hG_int.mono_set fun α hα ↦ ⟨hη0.trans hα.1, hα.2⟩
  have hGη_int : IntegrableOn Gη (Set.Ioo η 1) volume := by
    refine hG_int_η.mono' hGη_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (hGη_nn α hα)]; exact hGη_le_G α hα
  set S₁ : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.Iic η
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioo.inter measurableSet_Iic
  have hunion_α : Set.Ioo (0 : ℝ) 1 = S₁ ∪ Set.Ioo η 1 := by
    ext α; simp only [S₁, Set.mem_Ioo, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt α η).imp (fun hle_η ↦ ⟨⟨h0, h1⟩, hle_η⟩)
      (fun hgt_η ↦ ⟨hgt_η, h1⟩),
      fun h ↦ h.elim (fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨h0, h1⟩) (fun ⟨hgt_η, h1⟩ ↦ ⟨hη0.trans hgt_η, h1⟩)⟩
  have hdisj_α : Disjoint S₁ (Set.Ioo η 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hG_int_S₁ : IntegrableOn G S₁ volume := hG_int.mono_set Set.inter_subset_left
  have hdecomp :
      (∫ α in Set.Ioo (0 : ℝ) 1, G α) - (∫ α in Set.Ioo η 1, Gη α) =
        (∫ α in S₁, G α) + ∫ α in Set.Ioo η 1, (G α - Gη α) := by
    conv_lhs => rw [hunion_α]
    rw [MeasureTheory.setIntegral_union hdisj_α measurableSet_Ioo hG_int_S₁ hG_int_η,
      add_sub_assoc, ← MeasureTheory.integral_sub hG_int_η hGη_int]
  have hI2_nn : 0 ≤ ∫ α in S₁, G α :=
    MeasureTheory.setIntegral_nonneg hS₁_meas fun α hα ↦ hG_nn α hα.1
  have hI1_nn : 0 ≤ ∫ α in Set.Ioo η 1, (G α - Gη α) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun α hα ↦ sub_nonneg.mpr (hGη_le_G α hα)
  have hI2_le : (∫ α in S₁, G α) ≤ 2 * η - η * Real.log η := by
    have hmaj_ioc_η : IntegrableOn (fun α : ℝ ↦ 1 - Real.log α) (Set.Ioc (0 : ℝ) η) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hη0.le).mp (hmaj_ivl η).1
    calc (∫ α in S₁, G α)
        ≤ ∫ α in S₁, (1 - Real.log α) :=
          MeasureTheory.setIntegral_mono_on hG_int_S₁
            (hmaj_ioc_η.mono_set fun α hα ↦ ⟨hα.1.1, hα.2⟩) hS₁_meas fun α hα ↦ hG_le α hα.1
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) η, (1 - Real.log α) := by
          refine MeasureTheory.setIntegral_mono_set hmaj_ioc_η ?_
            (Filter.Eventually.of_forall fun α hα ↦ ⟨hα.1.1, hα.2⟩)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
          simp only [Pi.zero_apply]; linarith [Real.log_nonpos hα.1.le (hα.2.trans hη1)]
      _ = 2 * η - η * Real.log η := by
          rw [← intervalIntegral.integral_of_le hη0.le, (hmaj_ivl η).2]
  have hI1_le : (∫ α in Set.Ioo η 1, (G α - Gη α)) ≤ -η * Real.log η := by
    have hmaj_I1 : IntegrableOn (fun α : ℝ ↦ η * (1 / α)) (Set.Ioo η 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη1).mp
        ((intervalIntegral.intervalIntegrable_one_div
          (fun α hα ↦ by rw [Set.uIcc_of_le hη1] at hα; exact (hη0.trans_le hα.1).ne')
          continuousOn_id).const_mul η)).mono_set Set.Ioo_subset_Ioc_self
    have hpt : ∀ α ∈ Set.Ioo η 1, G α - Gη α ≤ η * (1 / α) := by
      intro α hα
      have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη0.trans hα.1, hα.2⟩
      have hunion_β : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) η ∪ Set.Ioo η 1 := by
        ext β; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt β η).imp (fun hle_η ↦ ⟨h0, hle_η⟩)
          (fun hgt_η ↦ ⟨hgt_η, h1⟩),
          fun h ↦ h.elim (fun ⟨h0, hle_η⟩ ↦ ⟨h0, hle_η.trans_lt (hα.1.trans hα.2)⟩)
            (fun ⟨hgt_η, h1⟩ ↦ ⟨hη0.trans hgt_η, h1⟩)⟩
      have hdisj_β : Disjoint (Set.Ioc (0 : ℝ) η) (Set.Ioo η 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hint_β1 : IntegrableOn (g α) (Set.Ioc (0 : ℝ) η) volume :=
        (hinner_int α hα').mono_set (by rw [hunion_β]; exact Set.subset_union_left)
      have hint_β2 : IntegrableOn (g α) (Set.Ioo η 1) volume :=
        (hinner_int α hα').mono_set (by rw [hunion_β]; exact Set.subset_union_right)
      have hsub_eq : G α - Gη α = ∫ β in Set.Ioc (0 : ℝ) η, g α β := by
        dsimp [G, Gη]; conv_lhs => rw [hunion_β]
        rw [MeasureTheory.setIntegral_union hdisj_β measurableSet_Ioo hint_β1 hint_β2]; ring
      rw [hsub_eq]
      calc (∫ β in Set.Ioc (0 : ℝ) η, g α β)
          ≤ ∫ _β in Set.Ioc (0 : ℝ) η, (1 / α) := by
            refine MeasureTheory.setIntegral_mono_on hint_β1 (integrableOn_const (by simp))
              measurableSet_Ioc fun β hβ ↦ ?_
            have h1 := hle α hα' β ⟨hβ.1, hβ.2.trans_lt (hα.1.trans hα.2)⟩
            rw [min_eq_right (hβ.2.trans hα.1.le)] at h1
            exact h1.trans_eq (by field_simp [(hη0.trans hα.1).ne', hβ.1.ne'])
        _ = η * (1 / α) := by
            rw [← intervalIntegral.integral_of_le hη0.le, intervalIntegral.integral_const,
              smul_eq_mul, sub_zero]
    calc (∫ α in Set.Ioo η 1, (G α - Gη α))
        ≤ ∫ α in Set.Ioo η 1, η * (1 / α) :=
          MeasureTheory.setIntegral_mono_on (hG_int_η.sub hGη_int) hmaj_I1 measurableSet_Ioo hpt
      _ = ∫ α in η..1, η * (1 / α) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη1]
      _ = -η * Real.log η := by
          rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hη0 zero_lt_one,
            Real.log_div one_ne_zero hη0.ne', Real.log_one, zero_sub]
          ring
  change |(∫ α in Set.Ioo (0 : ℝ) 1, G α) - (∫ α in Set.Ioo η 1, Gη α)| ≤ _
  rw [hdecomp, abs_of_nonneg (add_nonneg hI2_nn hI1_nn)]
  linarith

/-! ### Continuous Additive Kernel and Möbius Inversion -/

/-- Shifted upper progression bound $V' = \min\{N / \alpha, r / (\alpha \beta) - 1 / \beta\}$
for additive-type solutions. -/
noncomputable def addUpperVShift (N : ℕ) (α β r : ℝ) : ℝ :=
  min ((N : ℝ) / α) (r / (α * β) - 1 / β)

/-- Definitional unfolding of `addUpperVShift`. -/
theorem addUpperVShift_def (N : ℕ) (α β r : ℝ) :
    addUpperVShift N α β r = min ((N : ℝ) / α) (r / (α * β) - 1 / β) := by rfl

/-- Shifted lower progression bound $U' = \max\{1 / \alpha, r / (\alpha \beta) - N / \beta\}$
for additive-type solutions. -/
noncomputable def addLowerUShift (N : ℕ) (α β r : ℝ) : ℝ :=
  max (1 / α) (r / (α * β) - (N : ℝ) / β)

/-- Definitional unfolding of `addLowerUShift`. -/
theorem addLowerUShift_def (N : ℕ) (α β r : ℝ) :
    addLowerUShift N α β r = max (1 / α) (r / (α * β) - (N : ℝ) / β) := by rfl

/-- Continuous additive progression-length kernel
$F_N(\alpha, \beta, r) = \max\{0, V'(\alpha, \beta, r, N) - U'(\alpha, \beta, r, N)\}$. -/
noncomputable def addKernelF (N : ℕ) (α β r : ℝ) : ℝ :=
  max 0 (addUpperVShift N α β r - addLowerUShift N α β r)

/-- Definitional unfolding of `addKernelF`. -/
theorem addKernelF_def (N : ℕ) (α β r : ℝ) :
    addKernelF N α β r = max 0 (addUpperVShift N α β r - addLowerUShift N α β r) := by rfl

/-- Nonnegativity $0 \le F_N(\alpha, \beta, r)$ of `addKernelF`. -/
theorem addKernelF_nonneg (N : ℕ) (α β r : ℝ) : 0 ≤ addKernelF N α β r :=
  le_max_left 0 _

private lemma addKernelF_le_div_left (N : ℕ) {α : ℝ} (hα : 0 < α) (β r : ℝ) :
    addKernelF N α β r ≤ (N : ℝ) / α := by
  rw [addKernelF_def, addUpperVShift_def, addLowerUShift_def]
  refine max_le (div_nonneg (Nat.cast_nonneg N) hα.le) ?_
  linarith [min_le_left ((N : ℝ) / α) (r / (α * β) - 1 / β),
    show 0 ≤ 1 / α by positivity, le_max_left (1 / α) (r / (α * β) - (N : ℝ) / β)]

private lemma addKernelF_le_div_right (N : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    addKernelF N α β r ≤ (N : ℝ) / β := by
  rw [addKernelF_def, addUpperVShift_def, addLowerUShift_def]
  refine max_le (div_nonneg (Nat.cast_nonneg N) hβ.le) ?_
  linarith [min_le_right ((N : ℝ) / α) (r / (α * β) - 1 / β),
    show 0 ≤ 1 / β by positivity, le_max_right (1 / α) (r / (α * β) - (N : ℝ) / β)]

/-- Upper bound $F_N(\alpha, \beta, r) \le N / \max\{\alpha, \beta\}$ for $\alpha, \beta > 0$. -/
theorem addKernelF_le_div_max (N : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    addKernelF N α β r ≤ (N : ℝ) / max α β := by
  rcases le_total α β with hle | hle
  · rw [max_eq_right hle]; exact addKernelF_le_div_right N α hβ r
  · rw [max_eq_left hle]; exact addKernelF_le_div_left N hα β r

/-- Homogeneous scaling identity
$F_N(k \alpha, k \beta, r) = \frac{1}{k} F_N(\alpha, \beta, r / k)$ for $k > 0$. -/
theorem addKernelF_mul_left (N : ℕ) {k : ℝ} (hk : 0 < k) (α β r : ℝ) :
    addKernelF N (k * α) (k * β) r = (1 / k) * addKernelF N α β (r / k) := by
  have hV : addUpperVShift N (k * α) (k * β) r = (1 / k) * addUpperVShift N α β (r / k) := by
    rw [addUpperVShift_def, addUpperVShift_def, mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring_nf
  have hU : addLowerUShift N (k * α) (k * β) r = (1 / k) * addLowerUShift N α β (r / k) := by
    rw [addLowerUShift_def, addLowerUShift_def, mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring_nf
  rw [addKernelF_def, addKernelF_def, hV, hU, ← mul_sub, mul_max_of_nonneg _ _ (by positivity),
    mul_zero]

/-- Möbius-inversion expansion of `addMainTerm` removing the coprimality condition on $(u, v)$. -/
theorem addMainTerm_eq_sum_moebius (h : ℤ) (N : ℕ) :
    addMainTerm h N =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ k ∈ Finset.Icc 1 (N / d),
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
            ∑ u ∈ Finset.Icc 1 (N / (d * k)),
              ∑ v ∈ Finset.Icc 1 (N / (d * k)),
                addKernelF N (u : ℝ) (v : ℝ) ((h : ℝ) / ((d : ℝ) * (k : ℝ))) := by
  rw [addMainTerm_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_mem : d ∈ h.natAbs.divisors := (Finset.mem_filter.mp hd).1
  have hq_eq : ((h / (d : ℤ) : ℤ) : ℝ) = (h : ℝ) / (d : ℝ) := by
    have hd_dvd : (d : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd_mem)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd_mem).ne'
    apply mul_right_cancel₀ hd_ne
    rw [div_mul_cancel₀ _ hd_ne]; exact_mod_cast Int.ediv_mul_cancel hd_dvd
  have hinner_eq :
      (∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
              addUpperV u v N (h / (d : ℤ)) - addLowerU u v N (h / (d : ℤ))
            else 0) =
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            addKernelF N (u : ℝ) (v : ℝ) ((h : ℝ) / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
    have hite : ∀ L R : ℝ, (if L ≤ R then R - L else 0) = max 0 (R - L) := fun L R ↦ by
      split_ifs with hLR
      · exact (max_eq_right (sub_nonneg.mpr hLR)).symm
      · exact (max_eq_left (sub_nonpos.mpr (le_of_not_ge hLR))).symm
    rw [hite, addUpperV_sub_addLowerU hu1 hv1 (Finset.mem_filter.mp hv).2 (h / (d : ℤ)), hq_eq,
      addKernelF_def, addUpperVShift_def, addLowerUShift_def]
  rw [hinner_eq, sum_coprime_eq_sum_moebius_mul (N / d)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  rw [Nat.div_div_eq_div_mul N d k, div_eq_mul_one_div _ (k : ℝ), mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_mul, addKernelF_mul_left N hk_pos, div_div]

/-- Continuous double integral $S_N(h / (d k))$ approximating the inner discrete sum of
`addKernelF`. -/
noncomputable def addIntegralS (N d k : ℕ) (h : ℤ) : ℝ :=
  ∫ α in (1 : ℝ)..((N : ℝ) / ((d : ℝ) * (k : ℝ))),
    ∫ β in (1 : ℝ)..((N : ℝ) / ((d : ℝ) * (k : ℝ))),
      addKernelF N α β ((h : ℝ) / ((d : ℝ) * (k : ℝ)))

/-- Definitional unfolding of `addIntegralS`. -/
theorem addIntegralS_def (N d k : ℕ) (h : ℤ) :
    addIntegralS N d k h =
      ∫ α in (1 : ℝ)..((N : ℝ) / ((d : ℝ) * (k : ℝ))),
        ∫ β in (1 : ℝ)..((N : ℝ) / ((d : ℝ) * (k : ℝ))),
          addKernelF N α β ((h : ℝ) / ((d : ℝ) * (k : ℝ))) := by rfl

/-! ### Discrete-to-Integral Comparison and Archimedean Rescaling -/

private lemma addKernelF_eq_div_mul (N : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    addKernelF N α β r =
      max 0 (min ((N : ℝ) * β) (r - α) - max β (r - (N : ℝ) * α)) / (α * β) := by
  rw [addKernelF_def, addUpperVShift_def, addLowerUShift_def, eq_div_iff (mul_pos hα hβ).ne',
    max_mul_of_nonneg _ _ (by positivity), zero_mul, sub_mul,
    min_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity)]
  have hV1 : (N : ℝ) / α * (α * β) = (N : ℝ) * β := by field_simp [hα.ne']
  have hV2 : (r / (α * β) - 1 / β) * (α * β) = r - α := by field_simp [hα.ne', hβ.ne']
  have hU1 : 1 / α * (α * β) = β := by field_simp [hα.ne']
  have hU2 : (r / (α * β) - (N : ℝ) / β) * (α * β) = r - (N : ℝ) * α := by
    field_simp [hα.ne', hβ.ne']
  rw [hV1, hV2, hU1, hU2]

private lemma continuousOn_addKernelF (N : ℕ) (r : ℝ) :
    ContinuousOn (Function.uncurry (fun α β ↦ addKernelF N α β r))
      (Set.Ici 1 ×ˢ Set.Ici 1) := by
  have heq : Set.EqOn (Function.uncurry (fun α β ↦ addKernelF N α β r))
      (fun p : ℝ × ℝ ↦
        max 0 (min ((N : ℝ) * p.2) (r - p.1) - max p.2 (r - (N : ℝ) * p.1)) / (p.1 * p.2))
      (Set.Ici 1 ×ˢ Set.Ici 1) := fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦
    addKernelF_eq_div_mul N (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hβ) r
  refine (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (continuousOn_fst.mul continuousOn_snd) ?_).congr heq
  rintro ⟨α, β⟩ ⟨hα, hβ⟩
  exact (mul_pos (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hβ)).ne'

private lemma abs_addKernelF_sub_le {N : ℕ} (hN : 1 ≤ N) {u v α β : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (huα : u ≤ α) (hα1 : α ≤ u + 1)
    (hvβ : v ≤ β) (hβ1 : β ≤ v + 1) (r : ℝ) :
    |addKernelF N u v r - addKernelF N α β r| ≤ 4 * (N : ℝ) / (u * v) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hα_pos : 0 < α := hu_pos.trans_le huα
  have hβ_pos : 0 < β := hv_pos.trans_le hvβ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [addKernelF_eq_div_mul N hu_pos hv_pos r, addKernelF_eq_div_mul N hα_pos hβ_pos r]
  set A := max 0 (min ((N : ℝ) * v) (r - u) - max v (r - (N : ℝ) * u))
  set B := max 0 (min ((N : ℝ) * β) (r - α) - max β (r - (N : ℝ) * α))
  have hB0 : 0 ≤ B := le_max_left 0 _
  have hBα : B ≤ (N : ℝ) * α := max_le (by positivity)
    (by linarith [min_le_right ((N : ℝ) * β) (r - α), le_max_right β (r - (N : ℝ) * α)])
  have hBβ : B ≤ (N : ℝ) * β := max_le (by positivity)
    (by linarith [min_le_left ((N : ℝ) * β) (r - α), le_max_left β (r - (N : ℝ) * α)])
  have hAB : |A - B| ≤ 2 * (N : ℝ) := by
    refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
    have hNv : (N : ℝ) * v ≤ (N : ℝ) * β := mul_le_mul_of_nonneg_left hvβ (by positivity)
    have hNv1 : (N : ℝ) * β ≤ (N : ℝ) * v + (N : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hβ1 (Nat.cast_nonneg (α := ℝ) N)]
    have hNu : (N : ℝ) * u ≤ (N : ℝ) * α := mul_le_mul_of_nonneg_left huα (by positivity)
    have hNu1 : (N : ℝ) * α ≤ (N : ℝ) * u + (N : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hα1 (Nat.cast_nonneg (α := ℝ) N)]
    have hmin_lo : min ((N : ℝ) * v) (r - u) + (-1 : ℝ) ≤ min ((N : ℝ) * β) (r - α) := by
      rw [← min_add_add_right]; exact min_le_min (by linarith) (by linarith)
    have hmin_hi : min ((N : ℝ) * β) (r - α) ≤ min ((N : ℝ) * v) (r - u) + (N : ℝ) := by
      rw [← min_add_add_right]; exact min_le_min hNv1 (by linarith)
    have hmax_lo : max v (r - (N : ℝ) * u) + (-(N : ℝ)) ≤ max β (r - (N : ℝ) * α) := by
      rw [← max_add_add_right]; exact max_le_max (by linarith) (by linarith)
    have hmax_hi : max β (r - (N : ℝ) * α) ≤ max v (r - (N : ℝ) * u) + 1 := by
      rw [← max_add_add_right]; exact max_le_max hβ1 (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hsplit : A / (u * v) - B / (α * β) =
      (A - B) / (u * v) + B * ((α - u) / (u * α * v) + (β - v) / (α * v * β)) := by
    field_simp [hu_pos.ne', hv_pos.ne', hα_pos.ne', hβ_pos.ne']; ring
  have hterm1 : |(A - B) / (u * v)| ≤ 2 * (N : ℝ) / (u * v) := by
    rw [abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    exact div_le_div_of_nonneg_right hAB (by positivity)
  have hinv_nn : 0 ≤ (α - u) / (u * α * v) + (β - v) / (α * v * β) := by
    have : 0 ≤ α - u := sub_nonneg.mpr huα
    have : 0 ≤ β - v := sub_nonneg.mpr hvβ
    positivity
  have h2_1 : B * ((α - u) / (u * α * v)) ≤ (N : ℝ) / (u * v) := by
    have : α - u ≤ 1 := by linarith
    calc B * ((α - u) / (u * α * v)) ≤ ((N : ℝ) * α) * (1 / (u * α * v)) := by gcongr
      _ = (N : ℝ) / (u * v) := by field_simp [hu_pos.ne', hv_pos.ne', hα_pos.ne']
  have h2_2 : B * ((β - v) / (α * v * β)) ≤ (N : ℝ) / (u * v) := by
    have : β - v ≤ 1 := by linarith
    calc B * ((β - v) / (α * v * β)) ≤ ((N : ℝ) * β) * (1 / (α * v * β)) := by gcongr
      _ = (N : ℝ) / (α * v) := by field_simp [hv_pos.ne', hα_pos.ne', hβ_pos.ne']
      _ ≤ (N : ℝ) / (u * v) := by gcongr
  rw [hsplit]
  calc |(A - B) / (u * v) + B * ((α - u) / (u * α * v) + (β - v) / (α * v * β))|
      ≤ |(A - B) / (u * v)| + (B * ((α - u) / (u * α * v)) + B * ((β - v) / (α * v * β))) := by
        refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (mul_nonneg hB0 hinv_nn), mul_add]
    _ ≤ 2 * (N : ℝ) / (u * v) + ((N : ℝ) / (u * v) + (N : ℝ) / (u * v)) :=
        add_le_add hterm1 (add_le_add h2_1 h2_2)
    _ = 4 * (N : ℝ) / (u * v) := by ring

/-- Sum-of-unit-square oscillation bound on `addKernelF` over $1 \le u, v \le N / (d k)$. -/
theorem sum_integral_abs_addKernelF_sub_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (h : ℤ), 0 ≤ h → h ≤ 2 * (N : ℤ) ^ 2 →
        ∀ d k : ℕ, 1 ≤ d → d ≤ N → (d : ℤ) ∣ h → 1 ≤ k → k ≤ N / d →
          (∑ u ∈ Finset.Icc 1 (N / (d * k)),
            ∑ v ∈ Finset.Icc 1 (N / (d * k)),
              ∫ α in (u : ℝ)..((u : ℝ) + 1),
                ∫ β in (v : ℝ)..((v : ℝ) + 1),
                  |addKernelF N u v ((h : ℝ) / ((d : ℝ) * (k : ℝ))) -
                    addKernelF N α β ((h : ℝ) / ((d : ℝ) * (k : ℝ)))|) ≤
            C * (N : ℝ) * (Real.log N) ^ 2 := by
  refine ⟨36, by norm_num, fun N hN h _ _ d k _ _ _ _ _ ↦ ?_⟩
  set M : ℕ := N / (d * k)
  set r : ℝ := (h : ℝ) / ((d : ℝ) * (k : ℝ))
  have hMN : M ≤ N := Nat.div_le_self N (d * k)
  have hcell : ∀ u ∈ Finset.Icc 1 M, ∀ v ∈ Finset.Icc 1 M,
      (∫ α in (u : ℝ)..((u : ℝ) + 1),
        ∫ β in (v : ℝ)..((v : ℝ) + 1),
          |addKernelF N u v r - addKernelF N α β r|) ≤
        (4 * (N : ℝ) * (1 / (u : ℝ))) * (1 / (v : ℝ)) := by
    intro u hu v hv
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
    have hsub_uv : Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1) ⊆
        Set.Ici 1 ×ˢ Set.Ici 1 := fun p hp ↦ ⟨hu1.trans hp.1.1, hv1.trans hp.2.1⟩
    have hcont_cell : ContinuousOn
        (Function.uncurry fun α β ↦ |addKernelF N u v r - addKernelF N α β r|)
        (Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1)) :=
      (continuousOn_const.sub ((continuousOn_addKernelF N r).mono hsub_uv)).abs
    obtain ⟨hin, hout⟩ := intervalIntegrable_iterated_of_continuousOn
      (by linarith) (by linarith) hcont_cell
    have hstep1 : ∀ α ∈ Set.Icc (u : ℝ) ((u : ℝ) + 1),
        (∫ β in (v : ℝ)..((v : ℝ) + 1), |addKernelF N u v r - addKernelF N α β r|) ≤
          4 * (N : ℝ) / ((u : ℝ) * (v : ℝ)) := fun α hα ↦ by
      simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on
        (by linarith) (hin α hα) intervalIntegrable_const fun β hβ ↦
        abs_addKernelF_sub_le (by omega) hu1 hv1 hα.1 hα.2 hβ.1 hβ.2 r
    have hstep2 := intervalIntegral.integral_mono_on (by linarith) hout intervalIntegrable_const
      hstep1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep2
    exact hstep2.trans_eq (by ring)
  have hsum_inv := sum_Icc_inv_le_three_mul_log hN hMN
  have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
        ∫ α in (u : ℝ)..((u : ℝ) + 1), ∫ β in (v : ℝ)..((v : ℝ) + 1),
          |addKernelF N u v r - addKernelF N α β r|)
      ≤ ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
          (4 * (N : ℝ) * (1 / (u : ℝ))) * (1 / (v : ℝ)) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum (hcell u hu)
    _ = 4 * (N : ℝ) * (∑ u ∈ Finset.Icc 1 M, 1 / (u : ℝ)) *
          (∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ)) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 4 * (N : ℝ) * (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) := by gcongr
    _ = 36 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

private lemma abs_addMainTerm_one_le (h : ℤ) : |addMainTerm h 1| ≤ 1 := by
  rw [addMainTerm_eq_sum_moebius]
  have hsub : h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1) ⊆ {1} := fun d hd ↦ by
    rw [Finset.mem_filter] at hd; rw [Finset.mem_singleton]; omega
  let term : ℕ → ℝ := fun d ↦
    ∑ k ∈ Finset.Icc 1 (1 / d), ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
      ∑ u ∈ Finset.Icc 1 (1 / (d * k)), ∑ v ∈ Finset.Icc 1 (1 / (d * k)),
        addKernelF 1 (u : ℝ) (v : ℝ) ((h : ℝ) / ((d : ℝ) * (k : ℝ)))
  have hterm1 : term 1 = addKernelF 1 1 1 (h : ℝ) := by dsimp [term]; simp
  have hnn_d : ∀ d ∈ ({1} : Finset ℕ), 0 ≤ term d := fun d hd ↦ by
    rw [Finset.mem_singleton.mp hd, hterm1]; exact addKernelF_nonneg 1 1 1 _
  change |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1), term d| ≤ 1
  rw [abs_of_nonneg (Finset.sum_nonneg fun d hd ↦ hnn_d d (hsub hd))]
  calc ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1), term d
      ≤ ∑ d ∈ ({1} : Finset ℕ), term d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ ↦ hnn_d d hd
    _ = addKernelF 1 1 1 (h : ℝ) := by rw [Finset.sum_singleton, hterm1]
    _ ≤ 1 := by simpa using addKernelF_le_div_max 1 zero_lt_one zero_lt_one (h : ℝ)

/-- Approximation of `addMainTerm` by the Möbius-weighted sum of continuous integrals
`addIntegralS` up to $O_\varepsilon(N^{1 + \varepsilon})$. -/
theorem abs_addMainTerm_sub_sum_addIntegralS_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (h : ℤ), 0 ≤ h → h ≤ 2 * (N : ℤ) ^ 2 →
        |addMainTerm h N -
            ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
              ∑ k ∈ Finset.Icc 1 (N / d),
                ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
                  addIntegralS N d k h| ≤
          C * (N : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_integral_abs_addKernelF_sub_le
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := card_divisors_mul_log_pow_le 3 hε
  set C : ℝ := 1 + 3 * (6 + C₁) * K₃
  refine ⟨C, by positivity, fun N hN1 h hh0 hh2 ↦ ?_⟩
  rcases eq_or_lt_of_le hN1 with rfl | hN2
  · have hzero : (∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1),
        ∑ k ∈ Finset.Icc 1 (1 / d),
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * addIntegralS 1 d k h) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hd; obtain rfl : d = 1 := by omega
      rw [Nat.div_one, Finset.mem_Icc] at hk; obtain rfl : k = 1 := by omega
      simp [addIntegralS_def]
    rw [hzero, sub_zero, Nat.cast_one, Real.one_rpow, mul_one]
    exact (abs_addMainTerm_one_le h).trans
      (by dsimp [C]; linarith [show 0 ≤ 3 * (6 + C₁) * K₃ by positivity])
  · rw [addMainTerm_eq_sum_moebius]
    let D := h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
    have hcell : ∀ d ∈ D, ∀ k ∈ Finset.Icc 1 (N / d),
        |(∑ u ∈ Finset.Icc 1 (N / (d * k)), ∑ v ∈ Finset.Icc 1 (N / (d * k)),
            addKernelF N (u : ℝ) (v : ℝ) ((h : ℝ) / ((d : ℝ) * (k : ℝ)))) -
          addIntegralS N d k h| ≤ (6 + C₁) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      intro d hd k hk
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd_abs, _⟩, hd1, hdN⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkNd⟩
      set M : ℕ := N / (d * k)
      set X : ℝ := (N : ℝ) / ((d : ℝ) * (k : ℝ))
      set r : ℝ := (h : ℝ) / ((d : ℝ) * (k : ℝ))
      have hdk_le : d * k ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hkNd
      have hdk_pos : 0 < d * k := Nat.mul_pos hd1 hk1
      have hMX : (M : ℝ) ≤ X :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (d * k))
      have hXM1 : X ≤ (M : ℝ) + 1 := by
        dsimp [M, X]; rw [div_le_iff₀ (by positivity)]
        have hle : (N : ℝ) ≤ (N / (d * k) : ℕ) * ((d : ℝ) * (k : ℝ)) + (d : ℝ) * (k : ℝ) := by
          exact_mod_cast (Nat.lt_div_mul_add hdk_pos).le
        linarith
      have hXN : X ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hdk_pos)
      have hgrid := abs_sum_sub_iterated_integral_le hN2 (Nat.div_pos hdk_le hdk_pos)
        hMX hXM1 hXN
        ((continuousOn_addKernelF N r).mono
          (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
        (fun α β _ _ ↦ addKernelF_nonneg N α β r)
        (fun α β hα _ ↦ addKernelF_le_div_left N (zero_lt_one.trans_le hα) β r)
        (fun α β _ hβ ↦ addKernelF_le_div_right N α (zero_lt_one.trans_le hβ) r)
      have hlem := hC₁ N hN2 h hh0 hh2 d k hd1 hdN (Int.natCast_dvd.mpr hd_dvd_abs) hk1 hkNd
      have hlog1 : 3 * (N : ℝ) * Real.log (N : ℝ) ≤ 6 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith [one_le_two_mul_log_nat hN2,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (log_nat_pos hN2).le]
      rw [addIntegralS_def]; linarith [hgrid, hlem, hlog1]
    have hE_nn : 0 ≤ (6 + C₁) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
    have hsum := abs_sum_moebius_weighted_sub_le hN2 (Finset.filter_subset _ _) hE_nn hcell
    have hh_nat : h.natAbs ≤ 2 * N ^ 2 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hh0]; push_cast; exact hh2
    have hb3 := hK₃ hN2 hh_nat
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 + ε) := by positivity
    calc |_ - _|
        ≤ 3 * (h.natAbs.divisors.card : ℝ) * Real.log (N : ℝ) *
            ((6 + C₁) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := hsum
      _ = 3 * (6 + C₁) * ((h.natAbs.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          ring
      _ ≤ 3 * (6 + C₁) * (K₃ * (N : ℝ) ^ (1 + ε)) := by gcongr
      _ ≤ C * (N : ℝ) ^ (1 + ε) := by dsimp [C]; nlinarith

private lemma addRealDensity_bounds_and_trunc (lam : ℝ) :
    (0 ≤ addRealDensity lam ∧ addRealDensity lam ≤ 2) ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        |addRealDensity lam - addRealDensityTrunc lam η| ≤ 2 * η * (1 - Real.log η) := by
  let g : ℝ → ℝ → ℝ := fun α β ↦ max 0 (min β lam - max 0 (lam - α)) / (α * β)
  have hmeas : StronglyMeasurable (Function.uncurry g) :=
    Measurable.stronglyMeasurable ((measurable_const.max
      ((measurable_snd.min measurable_const).sub
        (measurable_const.max (measurable_const.sub measurable_fst)))).div
      (measurable_fst.mul measurable_snd))
  have hcont_β : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (g α) (Set.Ioo (0 : ℝ) 1) :=
    fun α hα ↦ (Continuous.continuousOn (by fun_prop)).div
      (continuousOn_const.mul continuousOn_id) fun β hβ ↦ (mul_pos hα.1 hβ.1).ne'
  have hnn : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g α β := fun α hα β hβ ↦
    div_nonneg (le_max_left 0 _) (mul_pos hα.1 hβ.1).le
  have hle : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, g α β ≤ min α β / (α * β) := by
    intro α hα β hβ
    refine div_le_div_of_nonneg_right (max_le (le_min hα.1.le hβ.1.le) (le_min ?_ ?_))
      (mul_pos hα.1 hβ.1).le
    · linarith [min_le_right β lam, le_max_right 0 (lam - α)]
    · linarith [min_le_left β lam, le_max_left 0 (lam - α)]
  obtain ⟨h0, h2, htr⟩ := iterated_Ioo_bounds_and_trunc hmeas hcont_β hnn hle
  have heq_full : addRealDensity lam =
      ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1, g α β := by
    rw [addRealDensity_def]; simp_rw [volume_real_Ioc_inter_sub_Ioc]; rfl
  have heq_trunc : ∀ η : ℝ,
      addRealDensityTrunc lam η = ∫ α in Set.Ioo η 1, ∫ β in Set.Ioo η 1, g α β := fun η ↦ by
    rw [addRealDensityTrunc_def]; simp_rw [volume_real_Ioc_inter_sub_Ioc]; rfl
  rw [heq_full]
  exact ⟨⟨h0, h2⟩, fun {η} hη0 hη1 ↦ by rw [heq_trunc η]; exact htr hη0 hη1⟩

private lemma integral_Icc_rescale {c η : ℝ} (hcη : c * η = 1) (f : ℝ → ℝ) :
    (∫ x in (1 : ℝ)..c, f x) = c * ∫ x in η..1, f (c * x) := by
  simpa only [hcη, mul_one, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a := η) (b := 1) f c).symm

/-- Asymptotic evaluation of `addIntegralS` in terms of `addRealDensity` with error
$O(N (\log N)^2)$. -/
theorem abs_addIntegralS_sub_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (h : ℤ), 0 ≤ h → h ≤ 2 * (N : ℤ) ^ 2 →
        ∀ d k : ℕ, 1 ≤ d → d ≤ N → (d : ℤ) ∣ h → 1 ≤ k → k ≤ N / d →
          |addIntegralS N d k h -
              ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) *
                addRealDensity ((h : ℝ) / (N : ℝ) ^ 2)| ≤
            C * (N : ℝ) * (Real.log N) ^ 2 := by
  refine ⟨16, by norm_num, fun N hN h _ _ d k hd _ _ hk hkNd ↦ ?_⟩
  have hdk_le : d * k ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hkNd
  have hdk_pos : 0 < d * k := Nat.mul_pos hd hk
  have hN_pos : (0 : ℝ) < N := by positivity
  have hdk_r_pos : (0 : ℝ) < (d : ℝ) * (k : ℝ) := by positivity
  set η : ℝ := ((d : ℝ) * (k : ℝ)) / (N : ℝ)
  set c : ℝ := (N : ℝ) / ((d : ℝ) * (k : ℝ))
  set lam : ℝ := (h : ℝ) / (N : ℝ) ^ 2
  set r : ℝ := (h : ℝ) / ((d : ℝ) * (k : ℝ))
  have hη0 : 0 < η := div_pos hdk_r_pos hN_pos
  have hη1 : η ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hdk_le)
  have hc_pos : 0 < c := div_pos hN_pos hdk_r_pos
  have hcη : c * η = 1 := by dsimp [c, η]; field_simp [hN_pos.ne', hdk_r_pos.ne']
  let wN : ℝ → ℝ → ℝ := fun α β ↦
    max 0 (min β (lam - α / (N : ℝ)) - max (β / (N : ℝ)) (lam - α)) / (α * β)
  let w0 : ℝ → ℝ → ℝ := fun α β ↦
    max 0 (min β lam - max 0 (lam - α)) / (α * β)
  have hS_eq : addIntegralS N d k h =
      ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * ∫ α in η..1, ∫ β in η..1, wN α β := by
    rw [addIntegralS_def]
    change (∫ α in (1 : ℝ)..c, ∫ β in (1 : ℝ)..c, addKernelF N α β r) = _
    rw [integral_Icc_rescale hcη]
    have dinner : ∀ α : ℝ,
        (∫ β in (1 : ℝ)..c, addKernelF N (c * α) β r) =
          c * ∫ β in η..1, addKernelF N (c * α) (c * β) r := fun α ↦
      integral_Icc_rescale hcη (fun β ↦ addKernelF N (c * α) β r)
    simp_rw [dinner, intervalIntegral.integral_const_mul]
    rw [← mul_assoc]
    have hker : ∀ α ∈ Set.uIcc η 1,
        (∫ β in η..1, addKernelF N (c * α) (c * β) r) =
          ((N : ℝ) / c) * ∫ β in η..1, wN α β := by
      intro α hα
      rw [Set.uIcc_of_le hη1] at hα
      have hα_pos : 0 < α := hη0.trans_le hα.1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [Set.uIcc_of_le hη1] at hβ
      have hβ_pos : 0 < β := hη0.trans_le hβ.1
      rw [addKernelF_mul_left N hc_pos α β r, addKernelF_eq_div_mul N hα_pos hβ_pos (r / c)]
      have hrc : r / c = (N : ℝ) * lam := by
        dsimp [r, c, lam]; field_simp [hN_pos.ne', hdk_r_pos.ne']
      rw [hrc]
      have hmin_N : min ((N : ℝ) * β) ((N : ℝ) * lam - α) =
          (N : ℝ) * min β (lam - α / (N : ℝ)) := by
        rw [mul_min_of_nonneg _ _ hN_pos.le]
        exact congrArg₂ min rfl (by field_simp [hN_pos.ne'])
      have hmax_N : max β ((N : ℝ) * lam - (N : ℝ) * α) =
          (N : ℝ) * max (β / (N : ℝ)) (lam - α) := by
        rw [mul_max_of_nonneg _ _ hN_pos.le]
        exact congrArg₂ max (by field_simp [hN_pos.ne']) (by ring)
      have hmax0 : ∀ x : ℝ, max 0 ((N : ℝ) * x) = (N : ℝ) * max 0 x := fun x ↦ by
        rw [mul_max_of_nonneg _ _ hN_pos.le, mul_zero]
      rw [hmin_N, hmax_N, ← mul_sub, hmax0]
      dsimp [wN]; field_simp [hc_pos.ne']
    rw [intervalIntegral.integral_congr hker, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1; dsimp [c]; field_simp [hdk_r_pos.ne']
  have htrunc_eq : addRealDensityTrunc lam η = ∫ α in η..1, ∫ β in η..1, w0 α β := by
    rw [addRealDensityTrunc_def]
    simp_rw [volume_real_Ioc_inter_sub_Ioc, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hη1]
    rfl
  have hwN_cont : ContinuousOn (Function.uncurry wN) (Set.Icc η 1 ×ˢ Set.Icc η 1) := by
    refine (Continuous.continuousOn (by fun_prop)).div
      (continuousOn_fst.mul continuousOn_snd) ?_
    rintro ⟨α, β⟩ ⟨hα, hβ⟩; exact (mul_pos (hη0.trans_le hα.1) (hη0.trans_le hβ.1)).ne'
  have hw0_cont : ContinuousOn (Function.uncurry w0) (Set.Icc η 1 ×ˢ Set.Icc η 1) := by
    refine (Continuous.continuousOn (by fun_prop)).div
      (continuousOn_fst.mul continuousOn_snd) ?_
    rintro ⟨α, β⟩ ⟨hα, hβ⟩; exact (mul_pos (hη0.trans_le hα.1) (hη0.trans_le hβ.1)).ne'
  obtain ⟨hwN_in, hwN_out⟩ := intervalIntegrable_iterated_of_continuousOn hη1 hη1 hwN_cont
  obtain ⟨hw0_in, hw0_out⟩ := intervalIntegrable_iterated_of_continuousOn hη1 hη1 hw0_cont
  have hshift_err :
      |(∫ α in η..1, ∫ β in η..1, wN α β) - (∫ α in η..1, ∫ β in η..1, w0 α β)| ≤
        (2 / (N : ℝ)) * (-Real.log η) := by
    have hsub_iter :
        (∫ α in η..1, ∫ β in η..1, wN α β) - (∫ α in η..1, ∫ β in η..1, w0 α β) =
          ∫ α in η..1, ∫ β in η..1, (wN α β - w0 α β) := by
      rw [← intervalIntegral.integral_sub hwN_out hw0_out]
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le hη1] at hα
      exact (intervalIntegral.integral_sub (hwN_in α hα) (hw0_in α hα)).symm
    have hpt_err : ∀ α ∈ Set.Icc η 1, ∀ β ∈ Set.Icc η 1,
        |wN α β - w0 α β| ≤ (1 / (N : ℝ)) * (1 / β + 1 / α) := by
      intro α hα β hβ
      have hα_pos : 0 < α := hη0.trans_le hα.1
      have hβ_pos : 0 < β := hη0.trans_le hβ.1
      dsimp [wN, w0]
      rw [← sub_div, abs_div, abs_of_pos (mul_pos hα_pos hβ_pos)]
      have hnum : |max 0 (min β (lam - α / (N : ℝ)) - max (β / (N : ℝ)) (lam - α)) -
          max 0 (min β lam - max 0 (lam - α))| ≤ (α + β) / (N : ℝ) := by
        refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
        have h1 : min β (lam - α / (N : ℝ)) ≤ min β lam :=
          min_le_min le_rfl (by linarith [div_nonneg hα_pos.le hN_pos.le])
        have h2 : min β lam ≤ min β (lam - α / (N : ℝ)) + α / (N : ℝ) := by
          rw [← min_add_add_right]
          exact min_le_min (by linarith [div_nonneg hα_pos.le hN_pos.le]) (by linarith)
        have h3 : max 0 (lam - α) ≤ max (β / (N : ℝ)) (lam - α) :=
          max_le_max (div_nonneg hβ_pos.le hN_pos.le) le_rfl
        have h4 : max (β / (N : ℝ)) (lam - α) ≤ max 0 (lam - α) + β / (N : ℝ) := by
          rw [← max_add_add_right]
          exact max_le_max (by linarith) (by linarith [div_nonneg hβ_pos.le hN_pos.le])
        rw [add_div, abs_le]; constructor <;> linarith
      exact (div_le_div_of_nonneg_right hnum (mul_pos hα_pos hβ_pos).le).trans_eq
        (by field_simp [hN_pos.ne', hα_pos.ne', hβ_pos.ne'])
    let maj : ℝ → ℝ → ℝ := fun α β ↦ (1 / (N : ℝ)) * (1 / β + 1 / α)
    have hmaj_cont : ContinuousOn (Function.uncurry maj) (Set.Icc η 1 ×ˢ Set.Icc η 1) := by
      refine continuousOn_const.mul ((continuousOn_const.div continuousOn_snd ?_).add
        (continuousOn_const.div continuousOn_fst ?_))
      · rintro ⟨_, β⟩ ⟨_, hβ⟩; exact (hη0.trans_le hβ.1).ne'
      · rintro ⟨α, _⟩ ⟨hα, _⟩; exact (hη0.trans_le hα.1).ne'
    obtain ⟨hmaj_in, hmaj_out⟩ := intervalIntegrable_iterated_of_continuousOn hη1 hη1 hmaj_cont
    have hsub_cont : ContinuousOn (Function.uncurry fun α β ↦ wN α β - w0 α β)
        (Set.Icc η 1 ×ˢ Set.Icc η 1) := hwN_cont.sub hw0_cont
    have hdiff_norm_out :=
      (intervalIntegrable_iterated_of_continuousOn hη1 hη1 hsub_cont).2.norm
    have hmaj_eval : (∫ α in η..1, ∫ β in η..1, maj α β) =
        (2 / (N : ℝ)) * (1 - η) * (-Real.log η) := by
      have hinner_eval : ∀ α ∈ Set.uIcc η 1,
          (∫ β in η..1, maj α β) = (1 / (N : ℝ)) * (-Real.log η + (1 - η) * (1 / α)) := by
        intro α hα; rw [Set.uIcc_of_le hη1] at hα
        have hinv_β : IntervalIntegrable (fun β : ℝ ↦ 1 / β) volume η 1 :=
          intervalIntegral.intervalIntegrable_one_div
            (fun β hβ ↦ by rw [Set.uIcc_of_le hη1] at hβ; exact (hη0.trans_le hβ.1).ne')
            continuousOn_id
        dsimp [maj]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hinv_β intervalIntegrable_const,
          integral_one_div_of_pos hη0 zero_lt_one, Real.log_div one_ne_zero hη0.ne',
          Real.log_one, zero_sub, intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_congr hinner_eval, intervalIntegral.integral_const_mul]
      have hinv_α : IntervalIntegrable (fun α : ℝ ↦ (1 - η) * (1 / α)) volume η 1 :=
        (intervalIntegral.intervalIntegrable_one_div
          (fun α hα ↦ by rw [Set.uIcc_of_le hη1] at hα; exact (hη0.trans_le hα.1).ne')
          continuousOn_id).const_mul (1 - η)
      rw [intervalIntegral.integral_add intervalIntegrable_const hinv_α,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_one_div_of_pos hη0 zero_lt_one,
        Real.log_div one_ne_zero hη0.ne', Real.log_one, zero_sub]; ring
    rw [hsub_iter]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := η) (b := 1)
      (f := fun α ↦ ∫ β in η..1, (wN α β - w0 α β)) hη1
    rw [Real.norm_eq_abs] at h1
    have h2 : (∫ α in η..1, ‖∫ β in η..1, (wN α β - w0 α β)‖) ≤
        ∫ α in η..1, ∫ β in η..1, maj α β := by
      refine intervalIntegral.integral_mono_on hη1 hdiff_norm_out hmaj_out fun α hα ↦ ?_
      exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun β ↦ wN α β - w0 α β) hη1).trans (intervalIntegral.integral_mono_on hη1
          ((hwN_in α hα).sub (hw0_in α hα)).norm (hmaj_in α hα)
          fun β hβ ↦ by simpa only [Real.norm_eq_abs] using hpt_err α hα β hβ)
    have h1_sub_η : 1 - η ≤ 1 := by linarith
    have hneg_log_nn : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη0.le hη1)
    calc |∫ α in η..1, ∫ β in η..1, (wN α β - w0 α β)|
        ≤ (2 / (N : ℝ)) * (1 - η) * (-Real.log η) := (h1.trans h2).trans_eq hmaj_eval
      _ ≤ (2 / (N : ℝ)) * 1 * (-Real.log η) := by gcongr
      _ = (2 / (N : ℝ)) * (-Real.log η) := by ring
  have htrunc_err := (addRealDensity_bounds_and_trunc lam).2 hη0 hη1
  rw [abs_sub_comm] at htrunc_err
  have hneg_log_le : -Real.log η ≤ Real.log (N : ℝ) := by
    have hinv_η : η⁻¹ = c := by dsimp [η, c]; field_simp [hN_pos.ne', hdk_r_pos.ne']
    rw [← Real.log_inv, hinv_η]
    exact Real.log_le_log hc_pos (div_le_self hN_pos.le (by exact_mod_cast hdk_pos))
  have hneg_log_nn : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη0.le hη1)
  have hpref_nn : 0 ≤ (N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ)) := by positivity
  rw [hS_eq, ← mul_sub, abs_mul, abs_of_nonneg hpref_nn]
  have hcomb : |(∫ α in η..1, ∫ β in η..1, wN α β) - addRealDensity lam| ≤
      (2 / (N : ℝ)) * (-Real.log η) + 2 * η * (1 - Real.log η) := by
    rw [← htrunc_eq] at hshift_err
    exact (abs_sub_le _ (addRealDensityTrunc lam η) _).trans (add_le_add hshift_err htrunc_err)
  have hpref_le : (N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ)) ≤ (N : ℝ) ^ 2 :=
    div_le_self (by positivity) (by exact_mod_cast hdk_pos)
  have hpref_mul_η : ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * η = (N : ℝ) := by
    dsimp [η]; field_simp [hN_pos.ne', hdk_r_pos.ne']
  calc ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) *
        |(∫ α in η..1, ∫ β in η..1, wN α β) - addRealDensity lam|
      ≤ ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) *
          ((2 / (N : ℝ)) * (-Real.log η) + 2 * η * (1 - Real.log η)) :=
        mul_le_mul_of_nonneg_left hcomb hpref_nn
    _ = ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * ((2 / (N : ℝ)) * (-Real.log η)) +
          2 * (((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * η) * (1 + (-Real.log η)) := by ring
    _ ≤ (N : ℝ) ^ 2 * ((2 / (N : ℝ)) * Real.log (N : ℝ)) +
          2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by rw [hpref_mul_η]; gcongr
    _ = 2 * (N : ℝ) + 4 * (N : ℝ) * Real.log (N : ℝ) := by field_simp [hN_pos.ne']; ring
    _ ≤ 16 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith [one_le_two_mul_log_nat hN, (log_nat_pos hN).le,
          mul_nonneg hN_pos.le (sq_nonneg (2 * Real.log (N : ℝ) - 1))]

/-! ### Asymptotic Formula for Additive-Type Solution Counts -/

private lemma nat_floor_div_eq {N d : ℕ} (hd : 1 ≤ d) :
    ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨(le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d), ?_⟩
  rw [div_lt_iff₀ hd_pos]
  linarith [show (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) by
    exact_mod_cast Nat.lt_div_mul_add hd]

/-- Asymptotic formula for the additive solution count `addSolCount h N` separating the
singular-series and Archimedean main term from `addErrorTerm h N`. -/
theorem abs_addSolCount_sub_main_add_error_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |(addSolCount h N : ℝ) -
            (addRealDensity ((h : ℝ) / (N : ℝ) ^ 2) / (riemannZeta 2).re *
              (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h + addErrorTerm h N)| ≤
          C * (N : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_addMainTerm_sub_sum_addIntegralS_le ε hε
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := abs_addIntegralS_sub_le
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := card_divisors_mul_log_pow_le 0 hε
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := card_divisors_mul_log_pow_le 3 hε
  set C : ℝ := 5 + C₁ + 3 * C₂ * K₃ + 6 * K₀
  refine ⟨C, by positivity, fun h N hh1 hN1 hh2 ↦ ?_⟩
  rw [addSolCount_eq_addMainTerm_add_addErrorTerm (h : ℤ) N (by exact_mod_cast hh1),
    add_sub_add_right_eq_sub]
  have hzeta_ge_one : 1 ≤ (riemannZeta 2).re := by
    rw [re_riemannZeta_two]; nlinarith [Real.pi_gt_three]
  have hzeta_inv_le : (riemannZeta 2).re⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hzeta_ge_one
  have hzeta_pos : 0 < (riemannZeta 2).re := re_riemannZeta_two_pos
  set ρ : ℝ := addRealDensity ((h : ℝ) / (N : ℝ) ^ 2)
  obtain ⟨hρ0, hρ2⟩ := (addRealDensity_bounds_and_trunc ((h : ℝ) / (N : ℝ) ^ 2)).1
  have hrec_nn : 0 ≤ Nat.reciprocalDivisorSum h := Nat.reciprocalDivisorSum_nonneg h
  rcases eq_or_lt_of_le hN1 with rfl | hN2
  · have hh_le2 : h ≤ 2 := by simpa using hh2
    have hrec_le : Nat.reciprocalDivisorSum h ≤ 2 := by
      rw [Nat.reciprocalDivisorSum_def]
      calc ∑ d ∈ h.divisors, (d : ℝ)⁻¹
          ≤ ∑ _d ∈ h.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_mem_divisors hd)
        _ = (h.divisors.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast (Nat.card_divisors_le_self h).trans hh_le2
    have hmain_le : |ρ / (riemannZeta 2).re * (1 : ℝ) ^ 2 * Nat.reciprocalDivisorSum h| ≤ 4 := by
      have hnn : 0 ≤ ρ / (riemannZeta 2).re * (1 : ℝ) ^ 2 * Nat.reciprocalDivisorSum h :=
        mul_nonneg (mul_nonneg (div_nonneg hρ0 hzeta_pos.le) (by positivity)) hrec_nn
      rw [abs_of_nonneg hnn, one_pow, mul_one, div_eq_mul_inv]
      have hρz : ρ * (riemannZeta 2).re⁻¹ ≤ 2 :=
        (mul_le_mul hρ2 hzeta_inv_le (by positivity) zero_le_two).trans_eq (mul_one 2)
      exact (mul_le_mul hρz hrec_le hrec_nn zero_le_two).trans_eq (by norm_num)
    rw [Nat.cast_one, Real.one_rpow, mul_one]; dsimp [C]
    exact (abs_sub _ _).trans (by
      linarith [abs_addMainTerm_one_le h, hmain_le,
        show 0 ≤ C₁ + 3 * C₂ * K₃ + 6 * K₀ by positivity])
  · have hh0_z : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg h
    have hh2_z : (h : ℤ) ≤ 2 * (N : ℤ) ^ 2 := by exact_mod_cast hh2
    let D := h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
    have hterm1 : |addMainTerm h N - ∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * addIntegralS N d k h| ≤
        C₁ * (N : ℝ) ^ (1 + ε) := by
      simpa only [Int.natAbs_natCast, D] using hC₁ N hN1 h hh0_z hh2_z
    have hterm2 :
        |(∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * addIntegralS N d k h) -
          ρ * (N : ℝ) ^ 2 *
            ∑ d ∈ D, (1 / (d : ℝ)) *
              ∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2| ≤
          3 * C₂ * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
      have hrew : ρ * (N : ℝ) ^ 2 *
          (∑ d ∈ D, (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / d),
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
          ∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
              (((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * ρ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [hrew]
      have h32 : ∀ d ∈ D, ∀ k ∈ Finset.Icc 1 (N / d),
          |addIntegralS N d k h - ((N : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ))) * ρ| ≤
            C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        intro d hd k hk
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hd1, hdN⟩
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkNd⟩
        simpa only [Int.cast_natCast, ρ] using
          hC₂ N hN2 h hh0_z hh2_z d k hd1 hdN (Int.natCast_dvd_natCast.mpr hd_dvd) hk1 hkNd
      exact (abs_sum_moebius_weighted_sub_le hN2 (Finset.filter_subset _ _)
        (by positivity) h32).trans_eq (by ring)
    have hterm3 :
        |ρ * (N : ℝ) ^ 2 *
            (∑ d ∈ D, (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / d),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
          ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * ∑ d ∈ D, (d : ℝ)⁻¹| ≤
          4 * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 0) := by
      have hrew : ρ * (N : ℝ) ^ 2 *
            (∑ d ∈ D, (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / d),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
          ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * (∑ d ∈ D, (d : ℝ)⁻¹) =
          ρ * (N : ℝ) ^ 2 * ∑ d ∈ D, (1 / (d : ℝ)) *
            ((∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
              (riemannZeta 2).re⁻¹) := by
        rw [div_eq_mul_inv, show ρ * (riemannZeta 2).re⁻¹ * (N : ℝ) ^ 2 * ∑ d ∈ D, (d : ℝ)⁻¹ =
          ρ * (N : ℝ) ^ 2 * ∑ d ∈ D, (1 / (d : ℝ)) * (riemannZeta 2).re⁻¹ by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hρ0 (by positivity))]
      have hd_moeb : ∀ d ∈ D,
          |(1 / (d : ℝ)) *
            ((∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
              (riemannZeta 2).re⁻¹)| ≤ 2 / (N : ℝ) := by
        intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hdN⟩
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hN_pos : (0 : ℝ) < N := by positivity
        have hm := abs_sum_moebius_div_sq_sub_le ((N : ℝ) / (d : ℝ))
          ((one_le_div hd_pos).mpr (by exact_mod_cast hdN))
        rw [nat_floor_div_eq hd1] at hm
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
        exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
          (by field_simp [hd_pos.ne', hN_pos.ne'])
      have hsum_le : |∑ d ∈ D, (1 / (d : ℝ)) *
          ((∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
            (riemannZeta 2).re⁻¹)| ≤ (h.divisors.card : ℝ) * (2 / (N : ℝ)) := by
        calc |∑ d ∈ D, _| ≤ ∑ _d ∈ D, (2 / (N : ℝ)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd_moeb)
          _ = (D.card : ℝ) * (2 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (h.divisors.card : ℝ) * (2 / (N : ℝ)) := by gcongr; exact Finset.filter_subset _ _
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ρ * (N : ℝ) ^ 2 * |∑ d ∈ D, _|
          ≤ 2 * (N : ℝ) ^ 2 * ((h.divisors.card : ℝ) * (2 / (N : ℝ))) := by gcongr
        _ = 4 * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 0) := by
            rw [pow_zero]; field_simp [hN_ne]; ring
    have hterm4 :
        |ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * (∑ d ∈ D, (d : ℝ)⁻¹) -
            ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h| ≤
          2 * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 0) := by
      rw [← mul_sub, abs_mul, abs_sub_comm]
      have hpref_nn : 0 ≤ ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 :=
        mul_nonneg (div_nonneg hρ0 hzeta_pos.le) (by positivity)
      have hpref_le : ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
        rw [div_eq_mul_inv]; have : ρ * (riemannZeta 2).re⁻¹ ≤ 2 * 1 := by gcongr
        nlinarith [sq_nonneg (N : ℝ)]
      rw [abs_of_nonneg hpref_nn, Nat.reciprocalDivisorSum_def]
      let D_tail := h.divisors.filter (fun d ↦ ¬ (1 ≤ d ∧ d ≤ N))
      have hsplit_div : (∑ d ∈ h.divisors, (d : ℝ)⁻¹) - (∑ d ∈ D, (d : ℝ)⁻¹) =
          ∑ d ∈ D_tail, (d : ℝ)⁻¹ := by
        have h := Finset.sum_filter_add_sum_filter_not h.divisors (fun d ↦ 1 ≤ d ∧ d ≤ N)
          (fun d : ℕ ↦ (d : ℝ)⁻¹)
        dsimp only [D, D_tail]; linarith
      have htail_le : ∑ d ∈ D_tail, (d : ℝ)⁻¹ ≤ (h.divisors.card : ℝ) / (N : ℝ) := by
        calc ∑ d ∈ D_tail, (d : ℝ)⁻¹
            ≤ ∑ _d ∈ D_tail, (N : ℝ)⁻¹ := Finset.sum_le_sum fun d hd ↦ by
              rw [Finset.mem_filter] at hd; have hd1 := Nat.pos_of_mem_divisors hd.1
              exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : N ≤ d))
          _ = (D_tail.card : ℝ) / (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ (h.divisors.card : ℝ) / (N : ℝ) := by gcongr; exact Finset.filter_subset _ _
      rw [hsplit_div, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * ∑ d ∈ D_tail, (d : ℝ)⁻¹
          ≤ (2 * (N : ℝ) ^ 2) * ((h.divisors.card : ℝ) / (N : ℝ)) := by gcongr
        _ = 2 * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 0) := by
            rw [pow_zero]; field_simp [hN_ne]
    have hb0 := hK₀ hN2 hh2; have hb3 := hK₃ hN2 hh2
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 + ε) := by positivity
    set S₁ := ∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d),
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * addIntegralS N d k h
    set S₂ := ρ * (N : ℝ) ^ 2 *
      ∑ d ∈ D, (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / d),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
    set S₃ := ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * ∑ d ∈ D, (d : ℝ)⁻¹
    set S₄ := ρ / (riemannZeta 2).re * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h
    have htri : |addMainTerm h N - S₄| ≤
        |addMainTerm h N - S₁| + |S₁ - S₂| + |S₂ - S₃| + |S₃ - S₄| := by
      linarith [abs_sub_le (addMainTerm h N) S₁ S₄, abs_sub_le S₁ S₂ S₄, abs_sub_le S₂ S₃ S₄]
    calc |addMainTerm h N - S₄|
        ≤ C₁ * (N : ℝ) ^ (1 + ε) +
            3 * C₂ * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) +
            6 * ((h.divisors.card : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 0) := by
          linarith [htri, hterm1, hterm2, hterm3, hterm4]
      _ ≤ C₁ * (N : ℝ) ^ (1 + ε) + 3 * C₂ * (K₃ * (N : ℝ) ^ (1 + ε)) +
            6 * (K₀ * (N : ℝ) ^ (1 + ε)) := by gcongr
      _ ≤ C * (N : ℝ) ^ (1 + ε) := by dsimp [C]; nlinarith

end Papers.arxiv_2605_15434
