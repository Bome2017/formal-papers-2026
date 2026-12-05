module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.PrimeSumEstimate

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.EulerProductBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2605_29111.PeakEstimate
import Papers.arxiv_2605_29111.PlancherelBounds

/-!
# Window Counterexample via $L^2$ Mellin–Plancherel Contradiction

Formalization of the $L^2$ Mellin–Plancherel contradiction argument and explicit scale-window
counterexample from Section 4 and Section 5 of Alexander P. Mangerel, *"On a conjecture of
Goldmakher"* (`arXiv:2605.29111`):

* `Papers.arxiv_2605_29111.alpha0Param_lt_one_third` and
  `Papers.arxiv_2605_29111.exists_admissible_counter_params`: non-emptiness of the admissible
  exponent interval $(\alpha_0(\delta), 1/3)$ for $\delta \in (0, \pi/12)$ and concrete existence
  of admissible parameter pairs $(\delta, \alpha)$ with $\beta(\delta, \alpha) \in (0, \alpha)$.
* `Papers.arxiv_2605_29111.exists_perturbed_window_counterexample`: for any admissible
  $(\delta, \alpha)$ and any $C > 0$, every $1$-bounded completely multiplicative function $f$
  agreeing with $f_{(\log x)^{-\alpha}, \delta}$ on primes $p > P_0$ (with $P_0 \le \log x$ and
  $x \ge x_0(C)$) violates both Goldmakher's conjecture bound and its averaged convolution bound
  at some scale $x^\ast \in (\exp((\log x)^{(1 + 2\beta(\delta, \alpha))/3}), x^{4 \log\log x}]$.
* `Papers.arxiv_2605_29111.exists_window_counterexample_counterFunc`: the unperturbed Section 4
  window counterexample for $f_{(\log x)^{-\alpha}, \delta}$ itself.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29111.alpha0Param_lt_one_third`
* `Papers.arxiv_2605_29111.exists_admissible_counter_params`
* `Papers.arxiv_2605_29111.exists_perturbed_window_counterexample`
* `Papers.arxiv_2605_29111.exists_window_counterexample_counterFunc`

## Source correspondence

Corresponds to Section 4 and Section 5 of `GoldConjV3.tex`:
* `eq:alpha0Bd` (range non-emptiness): `Papers.arxiv_2605_29111.alpha0Param_lt_one_third`,
  `Papers.arxiv_2605_29111.exists_admissible_counter_params`
* `eq:Bessel`, `eq:BessRef`, `eq:Tail`, `eq:BesselFiner`, `eq:M1fbyj`, `rem:counter`:
  `Papers.arxiv_2605_29111.exists_window_counterexample_counterFunc`
* `eq:xiPeakK`, `eq:fKtofxiK`:
  `Papers.arxiv_2605_29111.exists_perturbed_window_counterexample`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29111

open Complex Finset MeasureTheory
open scoped BigOperators

/-! ### Admissible Parameter Ranges -/

private lemma delta_mem_Ioo_half_of_lt_pi_div_twelve {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 12) : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨hδ0, by linarith [Real.pi_lt_four]⟩

/-- For $\delta \in (0, \pi / 12)$, the threshold exponent $\alpha_0(\delta)$ satisfies
$\alpha_0(\delta) < 1 / 3$, so the admissible interval $(\alpha_0(\delta), 1/3)$ is nonempty. -/
theorem alpha0Param_lt_one_third {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 12) :
    alpha0Param δ < 1 / 3 := by
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := delta_mem_Ioo_half_of_lt_pi_div_twelve hδ0 hδpi
  have hlt : alpha0Param δ < 4 * δ / Real.pi := (alpha0Param_mem_Ioo hδ).2
  have hdiv : 4 * δ / Real.pi < 1 / 3 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith
  exact hlt.trans hdiv

/-- For any $\delta_0 > 0$, there exist admissible parameters
$\delta \in (0, \min(\delta_0, \pi / 12))$ and $\alpha \in (\alpha_0(\delta), 1/3)$ satisfying
$\delta \in (0, 1/2)$ and $\beta(\delta, \alpha) \in (0, \alpha)$. -/
theorem exists_admissible_counter_params {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (min δ₀ (Real.pi / 12)),
      ∃ α ∈ Set.Ioo (alpha0Param δ) (1 / 3),
        δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ betaParam δ α ∈ Set.Ioo 0 α := by
  have hmin_pos : 0 < min δ₀ (Real.pi / 12) := lt_min hδ₀ (by positivity)
  set δ : ℝ := min δ₀ (Real.pi / 12) / 2
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (min δ₀ (Real.pi / 12)) := by
    dsimp only [δ]; exact ⟨by positivity, by linarith⟩
  have hδpi : δ < Real.pi / 12 := hδ_mem.2.trans_le (min_le_right _ _)
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    delta_mem_Ioo_half_of_lt_pi_div_twelve hδ_mem.1 hδpi
  have hα0_lt : alpha0Param δ < 1 / 3 := alpha0Param_lt_one_third hδ_mem.1 hδpi
  set α : ℝ := (alpha0Param δ + 1 / 3) / 2
  have hα_mem : α ∈ Set.Ioo (alpha0Param δ) (1 / 3) := by
    dsimp only [α]; exact ⟨by linarith, by linarith⟩
  have hα_one : α ∈ Set.Ioo (alpha0Param δ) 1 := ⟨hα_mem.1, by linarith [hα_mem.2]⟩
  exact ⟨δ, hδ_mem, α, hα_mem, hδ_half, betaParam_mem_Ioo hδ_half hα_one⟩

/-! ### Elementary Analytic and Set-Integral Helpers -/

private lemma exp_two_ge_four : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private lemma setIntegral_Ioi_split_three {H : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntegrableOn H (Set.Ioi 0) volume) :
    ∫ v in Set.Ioi (0 : ℝ), H v =
      (∫ v in Set.Ioc 0 a, H v) + (∫ v in Set.Ioc a b, H v) + (∫ v in Set.Ioi b, H v) := by
  have hsub1 : Set.Ioc (0 : ℝ) a ⊆ Set.Ioi 0 := fun _ hv ↦ hv.1
  have hsub2 : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ hv ↦ lt_of_le_of_lt ha hv.1
  have hsubb : Set.Ioi b ⊆ Set.Ioi 0 := fun _ hv ↦ lt_of_le_of_lt (ha.trans hab) hv
  have hu1 : Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha hab
  have hu2 : Set.Ioc (0 : ℝ) b ∪ Set.Ioi b = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (ha.trans hab)
  have hd1 : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hd2 : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [← hu2, MeasureTheory.setIntegral_union hd2 measurableSet_Ioi
    (hint.mono_set (hu1 ▸ Set.union_subset hsub1 hsub2)) (hint.mono_set hsubb),
    ← hu1, MeasureTheory.setIntegral_union hd1 measurableSet_Ioc
    (hint.mono_set hsub1) (hint.mono_set hsub2)]

private lemma setIntegral_Ioc_nat_sum {H : ℝ → ℝ} (n : ℕ)
    (hint : IntegrableOn H (Set.Ioi 0) volume) :
    ∫ v in Set.Ioc (0 : ℝ) (n : ℝ), H v =
      ∑ j ∈ Finset.range n, ∫ v in Set.Ioc (j : ℝ) ((j : ℝ) + 1), H v := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hu : Set.Ioc (0 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
        Set.Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ) := by
      push_cast
      exact Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg m) (by linarith)
    have hd : Disjoint (Set.Ioc (0 : ℝ) (m : ℝ)) (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hsub1 : Set.Ioc (0 : ℝ) (m : ℝ) ⊆ Set.Ioi 0 := fun _ hv ↦ hv.1
    have hsub2 : Set.Ioc (m : ℝ) ((m : ℝ) + 1) ⊆ Set.Ioi 0 :=
      fun _ hv ↦ lt_of_le_of_lt (Nat.cast_nonneg m) hv.1
    rw [← hu, MeasureTheory.setIntegral_union hd measurableSet_Ioc
      (hint.mono_set hsub1) (hint.mono_set hsub2), Finset.sum_range_succ, ih]

private lemma sum_Icc_rpow_neg_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-r) ≤ (1 / (1 - r)) * (n : ℝ) ^ (1 - r) := by
  set s : ℝ := 1 - r
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
  induction n with
  | zero =>
    simp [Real.zero_rpow hs_pos.ne']
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hstep : ((m + 1 : ℕ) : ℝ) ^ (-r) ≤
        (1 / s) * (((m + 1 : ℕ) : ℝ) ^ s - (m : ℝ) ^ s) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, Real.one_rpow,
          Real.zero_rpow hs_pos.ne', sub_zero, mul_one]
        exact (one_le_div hs_pos).mpr hs_le1
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hcont : ContinuousOn (fun u : ℝ ↦ u ^ s) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1
          exact (Real.hasDerivAt_rpow_const (p := s) (Or.inl hu_pos.ne')).continuousAt
            |>.continuousWithinAt
        have hder : ∀ u ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ ↦ u ^ s) (s * u ^ (s - 1)) u := fun u hu ↦
          Real.hasDerivAt_rpow_const (p := s) (Or.inl (hm_pos.trans hu.1).ne')
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ s)
          (fun u : ℝ ↦ s * u ^ (s - 1)) hlt hcont hder
        have hc_pos : 0 < c := hm_pos.trans hc_mem.1
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one] at hc_eq
        have hs1 : s - 1 = -r := by dsimp only [s]; ring
        rw [hs1] at hc_eq
        have hrpow_le : ((m + 1 : ℕ) : ℝ) ^ (-r) ≤ c ^ (-r) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos r)
            (Real.rpow_le_rpow hc_pos.le hc_mem.2.le hr0)
        rw [one_div_mul_eq_div, le_div_iff₀ hs_pos, ← hc_eq, mul_comm]
        exact mul_le_mul_of_nonneg_left hrpow_le hs_pos.le
    calc
      (∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-r)) + ((m + 1 : ℕ) : ℝ) ^ (-r)
        ≤ (1 / s) * (m : ℝ) ^ s + (1 / s) * (((m + 1 : ℕ) : ℝ) ^ s - (m : ℝ) ^ s) :=
          add_le_add ih hstep
      _ = (1 / s) * ((m + 1 : ℕ) : ℝ) ^ s := by ring

private lemma log_pow_sixteen_lt_rpow {L η : ℝ} (hL : 1 < L) (hη : 0 < η) :
    (Real.log L) ^ 16 < (1 / η) ^ 16 * L ^ (16 * η) := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hlog_pos : 0 < Real.log L := Real.log_pos hL
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos η)
  rw [Real.log_rpow hL_pos] at h1
  have hlt : Real.log L < (1 / η) * L ^ η := by
    rw [one_div_mul_eq_div, lt_div_iff₀ hη]
    linarith
  calc
    (Real.log L) ^ 16 < ((1 / η) * L ^ η) ^ 16 :=
      pow_lt_pow_left₀ hlt hlog_pos.le (by norm_num)
    _ = (1 / η) ^ 16 * (L ^ η) ^ (16 : ℕ) := mul_pow _ _ 16
    _ = (1 / η) ^ 16 * L ^ (16 * η) := by
      rw [← Real.rpow_natCast (L ^ η) 16, ← Real.rpow_mul hL_pos.le]
      congr 2
      push_cast
      ring

/-! ### Prime-Sum Perturbation and Mertens Window Comparisons -/

private lemma exp_two_primeReSum_perturbation_bounds {C_M : ℝ}
    (hM : ∀ {P₀ z : ℝ}, P₀ ≤ z → 2 ≤ z →
      ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) ≤ Real.log (Real.log z) + C_M)
    {x α δ P₀ : ℝ} {f : ArithmeticFunction ℂ}
    (hlogx : Real.exp 2 ≤ Real.log x) (hP₀ : P₀ ≤ Real.log x)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hf : IsOneBoundedCompMult f)
    (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = counterFunc ((Real.log x) ^ (-α)) δ p)
    (y : ℝ) :
    let f₀ := counterFunc ((Real.log x) ^ (-α)) δ
    let LL := Real.log (Real.log x)
    Real.exp (2 * primeReSum f y) ≤
      Real.exp (4 * C_M) * LL ^ 4 * Real.exp (2 * primeReSum f₀ y) ∧
    Real.exp (2 * primeReSum f₀ y) ≤
      Real.exp (4 * C_M) * LL ^ 4 * Real.exp (2 * primeReSum f y) := by
  intro f₀ LL
  have hlogx_ge2 : 2 ≤ Real.log x := by linarith [exp_two_ge_four]
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hLL_pos : 0 < LL := by linarith
  have hf₀ : IsOneBoundedCompMult f₀ :=
    isOneBoundedCompMult_counterFunc ((Real.log x) ^ (-α)) hδ
  have hdiff := abs_primeReSum_sub_le_of_eq_on_primes_gt
    (fun p _ ↦ hf.2 p) (fun p _ ↦ hf₀.2 p) heq y
  have hmert := hM hP₀ hlogx_ge2
  have habs := abs_le.mp hdiff
  have hpow4 : Real.exp (4 * Real.log LL) = LL ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hLL_pos]
  constructor
  · have hle : 2 * primeReSum f y ≤ 4 * C_M + 4 * Real.log LL + 2 * primeReSum f₀ y := by
      dsimp only [LL]; linarith [habs.2]
    calc
      Real.exp (2 * primeReSum f y)
        ≤ Real.exp (4 * C_M + 4 * Real.log LL + 2 * primeReSum f₀ y) := Real.exp_le_exp.mpr hle
      _ = Real.exp (4 * C_M) * Real.exp (4 * Real.log LL) * Real.exp (2 * primeReSum f₀ y) := by
        rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (4 * C_M) * LL ^ 4 * Real.exp (2 * primeReSum f₀ y) := by rw [hpow4]
  · have hle : 2 * primeReSum f₀ y ≤ 4 * C_M + 4 * Real.log LL + 2 * primeReSum f y := by
      dsimp only [LL]; linarith [habs.1]
    calc
      Real.exp (2 * primeReSum f₀ y)
        ≤ Real.exp (4 * C_M + 4 * Real.log LL + 2 * primeReSum f y) := Real.exp_le_exp.mpr hle
      _ = Real.exp (4 * C_M) * Real.exp (4 * Real.log LL) * Real.exp (2 * primeReSum f y) := by
        rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (4 * C_M) * LL ^ 4 * Real.exp (2 * primeReSum f y) := by rw [hpow4]

private lemma primesInRange_zero_eq_primesLE_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Pretentious.primesInRange 0 z = Nat.primesLE ⌊z⌋₊ := by
  ext p
  rw [Pretentious.mem_primesInRange, Nat.mem_primesLE]
  exact ⟨fun ⟨hpr, _, hpz⟩ ↦ ⟨(Nat.le_floor_iff hz).mpr hpz, hpr⟩,
    fun ⟨hpz, hpr⟩ ↦ ⟨hpr, Nat.cast_pos.mpr hpr.pos, (Nat.le_floor_iff hz).mp hpz⟩⟩

private lemma exp_two_primeReSum_le_on_mid_range {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {x v : ℝ} (hx_pos : 0 < x)
    (hlogx : Real.exp 2 ≤ Real.log x)
    (hv : v ∈ Set.Ioc (Real.log x) (4 * Real.log (Real.log x) * Real.log x)) :
    Real.exp (2 * primeReSum f (Real.exp v)) ≤
      16 * Real.exp 30 * (Real.log (Real.log x)) ^ 2 * Real.exp (2 * primeReSum f x) := by
  set L : ℝ := Real.log x
  set LL : ℝ := Real.log L
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; linarith [exp_two_ge_four]
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL, L]; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hLL_pos : 0 < LL := by linarith
  have hx_eq : Real.exp L = x := Real.exp_log hx_pos
  have hx_ge2 : 2 ≤ x := by
    rw [← hx_eq]; linarith [Real.add_one_le_exp L]
  have hx_le_ev : x ≤ Real.exp v := by
    rw [← hx_eq]; exact Real.exp_le_exp.mpr hv.1.le
  have hev_ge2 : 2 ≤ Real.exp v := hx_ge2.trans hx_le_ev
  have hsplit : primeReSum f (Real.exp v) - primeReSum f x ≤
      EulerProduct.mertensSecondSum (Real.exp v) - EulerProduct.mertensSecondSum x := by
    rw [primeReSum_def, primeReSum_def,
      ← Pretentious.primesInRange_union_primesInRange hx_pos.le hx_le_ev,
      Finset.sum_union (Pretentious.disjoint_primesInRange 0 x (Real.exp v)),
      add_sub_cancel_left]
    have hmert_split :
        EulerProduct.mertensSecondSum (Real.exp v) - EulerProduct.mertensSecondSum x =
          ∑ p ∈ Pretentious.primesInRange x (Real.exp v), 1 / (p : ℝ) := by
      rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
        ← primesInRange_zero_eq_primesLE_of_nonneg (Real.exp_pos v).le,
        ← primesInRange_zero_eq_primesLE_of_nonneg hx_pos.le,
        ← Pretentious.primesInRange_union_primesInRange hx_pos.le hx_le_ev,
        Finset.sum_union (Pretentious.disjoint_primesInRange 0 x (Real.exp v)),
        add_sub_cancel_left]
    rw [hmert_split]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Pretentious.mem_primesInRange.mp hp).1.pos
    exact div_le_div_of_nonneg_right
      ((le_abs_self (f p).re).trans ((Complex.abs_re_le_norm _).trans (hf p))) hp_pos.le
  have hm1 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hev_ge2)).2
  have hm2 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx_ge2)).1
  rw [Real.log_exp] at hm1
  have hv_ge2 : 2 ≤ v := hL_ge2.trans hv.1.le
  have h15_v : 15 / v ≤ 15 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos hv_ge2
  have h15_L : 15 / L ≤ 15 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos hL_ge2
  have hlog_v_sub : Real.log v - LL ≤ Real.log 4 + Real.log LL := by
    have hv_div : v / L ≤ 4 * LL := (div_le_iff₀ (by linarith)).mpr hv.2
    calc
      Real.log v - LL = Real.log (v / L) := (Real.log_div (by linarith) (by linarith)).symm
      _ ≤ Real.log (4 * LL) := Real.log_le_log (div_pos (by linarith) (by linarith)) hv_div
      _ = Real.log 4 + Real.log LL := Real.log_mul (by norm_num) hLL_pos.ne'
  have hdiff_le : 2 * primeReSum f (Real.exp v) ≤
      2 * Real.log 4 + 30 + 2 * Real.log LL + 2 * primeReSum f x := by
    dsimp only [LL, L] at hm2 h15_L ⊢
    linarith
  have hexp4 : Real.exp (2 * Real.log 4) = 16 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hexpLL : Real.exp (2 * Real.log LL) = LL ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hLL_pos]
  calc
    Real.exp (2 * primeReSum f (Real.exp v))
      ≤ Real.exp (2 * Real.log 4 + 30 + 2 * Real.log LL + 2 * primeReSum f x) :=
        Real.exp_le_exp.mpr hdiff_le
    _ = Real.exp (2 * Real.log 4) * Real.exp 30 * Real.exp (2 * Real.log LL) *
          Real.exp (2 * primeReSum f x) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ = 16 * Real.exp 30 * LL ^ 2 * Real.exp (2 * primeReSum f x) := by rw [hexp4, hexpLL]

/-! ### Fourier-Side Mellin–Plancherel Lower Bound -/

private lemma plancherel_peak_lower_bound {c_pk δ₀' C_pk' x_pk c_sh c_L : ℝ}
    (hC_pk' : 0 < C_pk') (hc_sh : 0 < c_sh) (hc_L : 0 < c_L)
    (hpeak : ∀ {x α δ P₀ : ℝ} {f : ArithmeticFunction ℂ},
      x_pk ≤ x → α ∈ Set.Ioo (0 : ℝ) (1 / 2) → δ ∈ Set.Ioo (0 : ℝ) δ₀' →
      P₀ ≤ Real.log x → IsOneBoundedCompMult f →
      (∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = counterFunc ((Real.log x) ^ (-α)) δ p) →
      let σ : ℝ := 1 + 1 / Real.log x
      let ξ : ℝ := (Real.log x) ^ (-α)
      C_pk' * ((σ - 1) ^ (-c_pk * δ) / (Real.log (Real.log x)) ^ 4) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) ≤
        ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
          riemannZeta ((σ : ℂ) + Complex.I * ξ)‖)
    (hshift : ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {x : ℝ}, 3 ≤ x → ∀ {ξ t : ℝ}, |t - ξ| ≤ 1 / Real.log x →
      c_sh * ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * ξ)‖ ≤
        ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * t)‖)
    (hLbd : ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      c_L * Real.exp (∑ p ∈ Pretentious.primesInRange 0 x,
          (f p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) ≤
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log x + Complex.I * t)‖)
    {x α δ P₀ : ℝ} {f : ArithmeticFunction ℂ}
    (hx_pk_le : x_pk ≤ x) (hx_pos : 0 < x) (hlogx : Real.exp 2 ≤ Real.log x)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) δ₀')
    (hP₀ : P₀ ≤ Real.log x) (hf : IsOneBoundedCompMult f)
    (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = counterFunc ((Real.log x) ^ (-α)) δ p) :
    let L : ℝ := Real.log x
    let LL : ℝ := Real.log L
    let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
    let H : ℝ → ℝ := fun v ↦ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * v / L)
    IntegrableOn H (Set.Ioi 0) volume ∧
    (c_sh ^ 2 * (C_pk' * c_L) ^ 2 / (8 * Real.pi)) * (L ^ (2 * c_pk * δ) / LL ^ 8) *
        Real.exp (2 * primeReSum f x) ≤
      (1 / L) * ∫ v in Set.Ioi (0 : ℝ), H v := by
  intro L LL g H
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hLL_pos : 0 < LL := by linarith
  have hx3 : 3 ≤ x := by
    rw [← Real.exp_log hx_pos]
    linarith [Real.add_one_le_exp L]
  set σ : ℝ := 1 + 1 / L
  set ξ : ℝ := L ^ (-α)
  have hinv_le1 : 1 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hL_pos]
  have hσ_le2 : σ ≤ 2 := by dsimp only [σ]; linarith
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos hL_pos (-α)
  have hξ_le1 : ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα.1])
  obtain ⟨hint_F, hpl⟩ := plancherel_avgPartialSum_zeta_mul hf hx3
  have hrhs_eq : (∫ v in Set.Ioi (0 : ℝ),
      ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * (σ - 1) * v)) =
      ∫ v in Set.Ioi (0 : ℝ), H v := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    dsimp only [H, σ]
    congr 2
    ring
  change Integrable (fun t : ℝ ↦ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2))
    volume at hint_F
  change (∫ t : ℝ, ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2)) =
    2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ),
      ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * (σ - 1) * v) at hpl
  rw [hrhs_eq] at hpl
  set I_ξ : Set ℝ := Set.Icc (ξ - 1 / L) (ξ + 1 / L)
  set K_const : ℝ := c_sh ^ 2 * ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ ^ 2 / 8
  have hpt : ∀ t ∈ I_ξ,
      K_const ≤ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2) := by
    intro t ht
    have htξ : |t - ξ| ≤ 1 / L := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_lo : -2 ≤ t := by linarith [ht.1]
    have ht_hi : t ≤ 2 := by linarith [ht.2]
    have hden_pos : 0 < σ ^ 2 + t ^ 2 := by positivity
    have hden_le8 : σ ^ 2 + t ^ 2 ≤ 8 := by nlinarith
    have hsh := hshift hf.1 hf.2 hx3 htξ
    have hcast_t : (1 + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ)) =
        (σ : ℂ) + Complex.I * (t : ℂ) := by dsimp only [σ, L]; push_cast; ring
    have hcast_ξ : (1 + 1 / (Real.log x : ℂ) + Complex.I * (ξ : ℂ)) =
        (σ : ℂ) + Complex.I * (ξ : ℂ) := by dsimp only [σ, L]; push_cast; ring
    rw [hcast_t, hcast_ξ] at hsh
    have hsq : c_sh ^ 2 * ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ ^ 2 ≤
        ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 := by
      calc
        c_sh ^ 2 * ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ ^ 2
          = (c_sh * ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsh 2
    calc
      K_const ≤ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / 8 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      _ ≤ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le8
  have hint_const : IntegrableOn (fun _ : ℝ ↦ K_const) I_ξ volume :=
    MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hI_le : (2 / L) * K_const ≤ 2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ), H v := by
    have h1 := MeasureTheory.setIntegral_mono_on hint_const hint_F.integrableOn
      measurableSet_Icc hpt
    have h2 : (∫ t in I_ξ, ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2)) ≤
        ∫ t : ℝ, ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2) :=
      MeasureTheory.setIntegral_le_integral hint_F (Filter.Eventually.of_forall fun _ ↦ by
        positivity)
    have hle_I : ξ - 1 / L ≤ ξ + 1 / L := by linarith [one_div_pos.mpr hL_pos]
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hle_I, smul_eq_mul,
      show (ξ + 1 / L) - (ξ - 1 / L) = 2 / L by ring] at h1
    linarith
  have hsξ_re : 1 < ((σ : ℂ) + Complex.I * (ξ : ℂ)).re := by simp [σ]; linarith
  have hLg_eq : ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ =
      ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
        riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ := by
    rw [Pretentious.LSeries_zeta_mul_eq_riemannZeta_mul hf.2 hsξ_re, mul_comm]
  have hpk := hpeak hx_pk_le hα hδ hP₀ hf heq
  change C_pk' * ((σ - 1) ^ (-c_pk * δ) / LL ^ 4) *
      (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) ≤
    ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * ξ) *
      riemannZeta ((σ : ℂ) + Complex.I * ξ)‖ at hpk
  rw [← hLg_eq] at hpk
  have hσ_rpow : (σ - 1) ^ (-c_pk * δ) = L ^ (c_pk * δ) := by
    have hsub : σ - 1 = L⁻¹ := by dsimp only [σ]; ring
    rw [hsub, Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le]
    congr 1
    ring
  have hzeta_ge : L ≤ ‖riemannZeta (σ : ℂ)‖ := by
    have hz := Pretentious.one_le_sub_one_mul_norm_riemannZeta hσ_gt1
    have hsub : σ - 1 = 1 / L := by dsimp only [σ]; ring
    rw [hsub, one_div_mul_eq_div, one_le_div hL_pos] at hz
    exact hz
  have hLf_ge : c_L * Real.exp (primeReSum f x) ≤ ‖LSeries (fun n ↦ f n) (σ : ℂ)‖ := by
    have h0 := hLbd hf.1 hf.2 0 hx3
    have hcast0 : (1 + 1 / (Real.log x : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = (σ : ℂ) := by
      dsimp only [σ, L]; push_cast; ring
    have hsum0 : (∑ p ∈ Pretentious.primesInRange 0 x,
        (f p * (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))).re / (p : ℝ)) = primeReSum f x := by
      rw [primeReSum_def]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp
    rwa [hcast0, hsum0] at h0
  have hLg_ge : C_pk' * c_L * (L ^ (c_pk * δ) / LL ^ 4) * L * Real.exp (primeReSum f x) ≤
      ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ := by
    rw [hσ_rpow] at hpk
    have hprod : c_L * Real.exp (primeReSum f x) * L ≤
        ‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖ :=
      mul_le_mul hLf_ge hzeta_ge hL_pos.le (norm_nonneg _)
    calc
      C_pk' * c_L * (L ^ (c_pk * δ) / LL ^ 4) * L * Real.exp (primeReSum f x)
        = C_pk' * (L ^ (c_pk * δ) / LL ^ 4) * (c_L * Real.exp (primeReSum f x) * L) := by ring
      _ ≤ C_pk' * (L ^ (c_pk * δ) / LL ^ 4) *
          (‖LSeries (fun n ↦ f n) (σ : ℂ)‖ * ‖riemannZeta (σ : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ := hpk
  have hLg_sq : (C_pk' * c_L) ^ 2 * (L ^ (2 * c_pk * δ) / LL ^ 8) * L ^ 2 *
      Real.exp (2 * primeReSum f x) ≤ ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hLg_ge 2
    have hrp2 : (L ^ (c_pk * δ)) ^ (2 : ℕ) = L ^ (2 * c_pk * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      congr 1; push_cast; ring
    have hexp2 : (Real.exp (primeReSum f x)) ^ (2 : ℕ) = Real.exp (2 * primeReSum f x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      (C_pk' * c_L) ^ 2 * (L ^ (2 * c_pk * δ) / LL ^ 8) * L ^ 2 *
          Real.exp (2 * primeReSum f x)
        = (C_pk' * c_L * (L ^ (c_pk * δ) / LL ^ 4) * L * Real.exp (primeReSum f x)) ^ 2 := by
          rw [← hrp2, ← hexp2]; ring
      _ ≤ ‖LSeries g ((σ : ℂ) + Complex.I * ξ)‖ ^ 2 := hsq
  have hmain : (c_sh ^ 2 * (C_pk' * c_L) ^ 2 / (8 * Real.pi)) * (L ^ (2 * c_pk * δ) / LL ^ 8) *
      Real.exp (2 * primeReSum f x) ≤ (1 / L) * ∫ v in Set.Ioi (0 : ℝ), H v := by
    have hmul : (2 / L) * (c_sh ^ 2 * ((C_pk' * c_L) ^ 2 * (L ^ (2 * c_pk * δ) / LL ^ 8) *
        L ^ 2 * Real.exp (2 * primeReSum f x)) / 8) ≤ (2 / L) * K_const := by
      dsimp only [K_const]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLg_sq (sq_nonneg _)) (by norm_num))
        (by positivity)
    have hcomb := hmul.trans hI_le
    have hpos_den : 0 < 2 * Real.pi * L := by positivity
    rw [← mul_le_mul_iff_right₀ hpos_den]
    have hlhs : 2 * Real.pi * L *
        ((c_sh ^ 2 * (C_pk' * c_L) ^ 2 / (8 * Real.pi)) * (L ^ (2 * c_pk * δ) / LL ^ 8) *
          Real.exp (2 * primeReSum f x)) =
        (2 / L) * (c_sh ^ 2 * ((C_pk' * c_L) ^ 2 * (L ^ (2 * c_pk * δ) / LL ^ 8) *
          L ^ 2 * Real.exp (2 * primeReSum f x)) / 8) := by
      field_simp [Real.pi_pos.ne', hL_pos.ne']
    have hrhs : 2 * Real.pi * L * ((1 / L) * ∫ v in Set.Ioi (0 : ℝ), H v) =
        2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ), H v := by
      field_simp [hL_pos.ne']
    rw [hlhs, hrhs]
    exact hcomb
  refine ⟨?_, hmain⟩
  by_contra hni
  have hzero : ∫ v in Set.Ioi (0 : ℝ), H v = 0 := MeasureTheory.integral_undef hni
  rw [hzero, mul_zero] at hmain
  have hδ_pos : 0 < δ := hδ.1
  have hlhs_pos : 0 < (c_sh ^ 2 * (C_pk' * c_L) ^ 2 / (8 * Real.pi)) *
      (L ^ (2 * c_pk * δ) / LL ^ 8) * Real.exp (2 * primeReSum f x) := by positivity
  linarith

/-! ### Phase-Side Upper Bounds on the Tail, Middle, and Unit Ranges -/

private lemma tail_phase_integral_le {f : ArithmeticFunction ℂ} (hf : IsOneBoundedCompMult f)
    {x : ℝ} (hlogx : Real.exp 2 ≤ Real.log x)
    (hint : IntegrableOn
      (fun v : ℝ ↦ ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / Real.log x)) (Set.Ioi 0) volume) :
    let L : ℝ := Real.log x
    let V_top : ℝ := 4 * Real.log L * L
    (1 / L) * ∫ v in Set.Ioi V_top,
      ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / L) ≤ 7 := by
  intro L V_top
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  let H : ℝ → ℝ := fun v ↦ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * v / L)
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  have hLL_ge2 : 2 ≤ Real.log L := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hV_ge32 : 32 ≤ V_top := by dsimp only [V_top]; nlinarith
  have hneg : -(1 / L) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hL_pos)
  have hint_dom : IntegrableOn (fun v : ℝ ↦ 100 * L ^ 2 * Real.exp (-(1 / L) * v))
      (Set.Ioi V_top) volume := (integrableOn_exp_mul_Ioi hneg V_top).const_mul (100 * L ^ 2)
  have hsub : Set.Ioi V_top ⊆ Set.Ioi 0 := fun _ hv ↦ lt_of_le_of_lt (by linarith) hv
  have hmono := MeasureTheory.setIntegral_mono_on (hint.mono_set hsub) hint_dom measurableSet_Ioi
    fun v hv ↦ by
      have hv_gt : 32 < v := lt_of_le_of_lt hV_ge32 hv
      have hev_ge2 : 2 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      have havg := norm_avgPartialSum_zeta_mul_le_mul_log hf hev_ge2
      rw [Real.log_exp] at havg
      have havg_sq : ‖avgPartialSum g (Real.exp v)‖ ^ 2 ≤ 25 * v ^ 2 := by
        calc
          ‖avgPartialSum g (Real.exp v)‖ ^ 2 ≤ (5 * v) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) havg 2
          _ = 25 * v ^ 2 := by ring
      have hu : v / (2 * L) ≤ Real.exp (v / (2 * L)) := by
        linarith [Real.add_one_le_exp (v / (2 * L))]
      have hv_sq : v ^ 2 ≤ 4 * L ^ 2 * Real.exp (v / L) := by
        have hsq := pow_le_pow_left₀ (by positivity) hu 2
        have hexp : (Real.exp (v / (2 * L))) ^ 2 = Real.exp (v / L) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, hexp] at hsq
        have hpos : 0 < (2 * L) ^ 2 := by positivity
        rw [div_le_iff₀ hpos] at hsq
        linarith
      calc
        H v ≤ (25 * (4 * L ^ 2 * Real.exp (v / L))) * Real.exp (-2 * v / L) :=
          mul_le_mul_of_nonneg_right
            (havg_sq.trans (mul_le_mul_of_nonneg_left hv_sq (by norm_num)))
            (Real.exp_pos _).le
        _ = 100 * L ^ 2 * (Real.exp (v / L) * Real.exp (-2 * v / L)) := by ring
        _ = 100 * L ^ 2 * Real.exp (-(1 / L) * v) := by
          rw [← Real.exp_add]; congr 2; ring
  have heval : ∫ v in Set.Ioi V_top, 100 * L ^ 2 * Real.exp (-(1 / L) * v) =
      100 * L ^ 3 * Real.exp (-(4 * Real.log L)) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg V_top]
    have harg : -(1 / L) * V_top = -(4 * Real.log L) := by
      dsimp only [V_top]; field_simp [hL_pos.ne']
    rw [harg]
    field_simp [hL_pos.ne']
  have hexp4 : Real.exp (-(4 * Real.log L)) = 1 / L ^ 4 := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log L = ((4 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos, one_div]
  calc
    (1 / L) * ∫ v in Set.Ioi V_top, H v
      ≤ (1 / L) * (100 * L ^ 3 * Real.exp (-(4 * Real.log L))) :=
        mul_le_mul_of_nonneg_left (hmono.trans_eq heval) (by positivity)
    _ = 100 / L ^ 2 := by rw [hexp4]; field_simp [hL_pos.ne']
    _ ≤ 100 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    _ ≤ 7 := by norm_num

private lemma mid_phase_integral_le {f : ArithmeticFunction ℂ} (hf : IsOneBoundedCompMult f)
    {x β C₁ : ℝ} (hx_pos : 0 < x) (hlogx : Real.exp 2 ≤ Real.log x)
    (hβ1 : β < 1) (hC₁ : 0 < C₁)
    (hint : IntegrableOn
      (fun v : ℝ ↦ ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / Real.log x)) (Set.Ioi 0) volume)
    (hcontra : ∀ Z : ℝ,
      Real.exp ((Real.log x) ^ ((1 + 2 * β) / 3)) < Z →
      Z ≤ x ^ (4 * Real.log (Real.log x)) →
      ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) Z‖ ≤
        C₁ * (1 + Real.exp (primeReSum f Z))) :
    let L : ℝ := Real.log x
    let LL : ℝ := Real.log L
    (1 / L) * ∫ v in Set.Ioc ((⌊L⌋₊ : ℝ) + 1) (4 * LL * L),
      ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / L) ≤
      8 * LL * C₁ ^ 2 * (1 + 16 * Real.exp 30 * LL ^ 2 * Real.exp (2 * primeReSum f x)) := by
  intro L LL
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  let H : ℝ → ℝ := fun v ↦ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * v / L)
  set A : ℝ := (⌊L⌋₊ : ℝ) + 1
  set V_top : ℝ := 4 * LL * L
  set M_mid : ℝ := 2 * C₁ ^ 2 * (1 + 16 * Real.exp 30 * LL ^ 2 * Real.exp (2 * primeReSum f x))
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hL_lt_A : L < A := Nat.lt_floor_add_one L
  have hA_le_V : A ≤ V_top := by
    have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL_pos.le
    dsimp only [A, V_top]
    nlinarith
  have hsub : Set.Ioc A V_top ⊆ Set.Ioi 0 := fun _ hv ↦ lt_of_le_of_lt (by positivity) hv.1
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M_mid) (Set.Ioc A V_top) volume :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono := MeasureTheory.setIntegral_mono_on (hint.mono_set hsub) hint_const measurableSet_Ioc
    fun v hv ↦ by
      have hL_lt_v : L < v := hL_lt_A.trans hv.1
      have hJ₀_lt_v : L ^ ((1 + 2 * β) / 3) < v := by
        have hrp : L ^ ((1 + 2 * β) / 3) < L ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
        rw [Real.rpow_one] at hrp
        exact hrp.trans hL_lt_v
      have hZ_lo : Real.exp (L ^ ((1 + 2 * β) / 3)) < Real.exp v := Real.exp_lt_exp.mpr hJ₀_lt_v
      have hZ_hi : Real.exp v ≤ x ^ (4 * LL) := by
        rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (4 * LL) = V_top by
          dsimp only [V_top, L]; ring]
        exact Real.exp_le_exp.mpr hv.2
      have hbd := hcontra (Real.exp v) hZ_lo hZ_hi
      have hsq : ‖avgPartialSum g (Real.exp v)‖ ^ 2 ≤
          2 * C₁ ^ 2 * (1 + Real.exp (2 * primeReSum f (Real.exp v))) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        have hexp2 : (Real.exp (primeReSum f (Real.exp v))) ^ 2 =
            Real.exp (2 * primeReSum f (Real.exp v)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : (C₁ * (1 + Real.exp (primeReSum f (Real.exp v)))) ^ 2 ≤
            2 * C₁ ^ 2 * (1 + (Real.exp (primeReSum f (Real.exp v))) ^ 2) := by
          nlinarith [sq_nonneg (C₁ * (1 - Real.exp (primeReSum f (Real.exp v))))]
        rw [hexp2] at h2
        exact h1.trans h2
      have hexp_v : Real.exp (-2 * v / L) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le)
      have hmert := exp_two_primeReSum_le_on_mid_range hf.2 hx_pos hlogx ⟨hL_lt_v, hv.2⟩
      calc
        H v ≤ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_v (sq_nonneg _)
        _ ≤ 2 * C₁ ^ 2 * (1 + Real.exp (2 * primeReSum f (Real.exp v))) := by linarith
        _ ≤ M_mid := by dsimp only [M_mid, LL, L] at hmert ⊢; nlinarith
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hA_le_V, smul_eq_mul] at hmono
  have hlen : V_top - A ≤ 4 * LL * L := by
    have hA_pos : 0 ≤ A := by positivity
    dsimp only [V_top]; linarith
  have hM_nn : 0 ≤ M_mid := by positivity
  calc
    (1 / L) * ∫ v in Set.Ioc A V_top, H v
      ≤ (1 / L) * ((V_top - A) * M_mid) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ (1 / L) * ((4 * LL * L) * M_mid) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM_nn) (by positivity)
    _ = 4 * LL * M_mid := by field_simp [hL_pos.ne']
    _ = 8 * LL * C₁ ^ 2 * (1 + 16 * Real.exp 30 * LL ^ 2 * Real.exp (2 * primeReSum f x)) := by
      dsimp only [M_mid]; ring

private lemma sum_counterFunc_exp_two_primeReSum_le {C_sm C_lg : ℝ}
    (hsmall : ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      2 ≤ y → y ≤ Real.exp (1 / |ξ|) →
      |primeReSum (counterFunc ξ δ) y - (1 - δ) * Real.log (Real.log y)| ≤ C_sm)
    (hlarge : ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      Real.exp (1 / |ξ|) < y →
      |primeReSum (counterFunc ξ δ) y -
        ((1 - δ) * Real.log (1 / |ξ|) -
          (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log y))| ≤ C_lg)
    {x δ α : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 12)
    (hα : α ∈ Set.Ioo (alpha0Param δ) (1 / 3)) (hlogx : Real.exp 2 ≤ Real.log x) :
    let L : ℝ := Real.log x
    let f₀ := counterFunc (L ^ (-α)) δ
    (1 / L) * ∑ j ∈ Finset.Icc 1 ⌊L⌋₊, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) ≤
      Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * betaParam δ α) := by
  intro L f₀
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := delta_mem_Ioo_half_of_lt_pi_div_twelve hδ0 hδpi
  have hα_pos : 0 < α := (alpha0Param_mem_Ioo hδ_half).1.trans hα.1
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  set ξ : ℝ := L ^ (-α)
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos hL_pos (-α)
  have hξ_le1 : ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hξ_mem : ξ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hξ_le1⟩
  have habs_ξ : |ξ| = ξ := abs_of_pos hξ_pos
  have hinv_ξ : 1 / |ξ| = L ^ α := by
    rw [habs_ξ, one_div]; dsimp only [ξ]; rw [Real.rpow_neg hL_pos.le, inv_inv]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊L⌋₊)
    (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α), mul_add]
  refine add_le_add ?_ ?_
  · have hsub_sm : (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α) ⊆
        Finset.Icc 1 ⌊L ^ α⌋₊ := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨hj.1.1, (Nat.le_floor_iff (by positivity)).mpr hj.2⟩
    have hterm_sm : ∀ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α),
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) ≤
          Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1.1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
      have hej_ge2 : 2 ≤ Real.exp (j : ℝ) := by
        linarith [Real.exp_le_exp.mpr hj1, Real.add_one_le_exp (1 : ℝ)]
      have hej_le : Real.exp (j : ℝ) ≤ Real.exp (1 / |ξ|) := by
        rw [hinv_ξ]; exact Real.exp_le_exp.mpr hj.2
      have hsm := (abs_le.mp (hsmall hδ_half hξ_mem hξ_pos.ne' hej_ge2 hej_le)).2
      rw [Real.log_exp] at hsm
      have hlogj : Real.log (j : ℝ) ≤ α * Real.log L := by
        calc
          Real.log (j : ℝ) ≤ Real.log (L ^ α) := Real.log_le_log hj_pos hj.2
          _ = α * Real.log L := Real.log_rpow hL_pos α
      have h1δ_pos : 0 < 1 - δ := by linarith [hδ_half.2]
      have h2R : 2 * primeReSum f₀ (Real.exp (j : ℝ)) ≤
          2 * C_sm + (2 * (1 - δ) * α) * Real.log L := by
        nlinarith
      calc
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
          ≤ Real.exp (2 * C_sm + (2 * (1 - δ) * α) * Real.log L) := Real.exp_le_exp.mpr h2R
        _ = Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L)]
    have hsum1 : ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α),
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) ≤
        Real.exp (2 * C_sm) * L ^ ((3 - 2 * δ) * α) := by
      calc
        ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α),
            Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
          ≤ ∑ _j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α),
              Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α) := Finset.sum_le_sum hterm_sm
        _ ≤ ∑ _j ∈ Finset.Icc 1 ⌊L ^ α⌋₊,
              Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sm fun _ _ _ ↦ by positivity
        _ = (⌊L ^ α⌋₊ : ℝ) * (Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ L ^ α * (Real.exp (2 * C_sm) * L ^ (2 * (1 - δ) * α)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = Real.exp (2 * C_sm) * (L ^ α * L ^ (2 * (1 - δ) * α)) := by ring
        _ = Real.exp (2 * C_sm) * L ^ ((3 - 2 * δ) * α) := by
          rw [← Real.rpow_add hL_pos]; congr 2; ring
    calc
      (1 / L) * ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ (j : ℝ) ≤ L ^ α),
          Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
        ≤ (1 / L) * (Real.exp (2 * C_sm) * L ^ ((3 - 2 * δ) * α)) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = Real.exp (2 * C_sm) * (L ^ (-1 : ℝ) * L ^ ((3 - 2 * δ) * α)) := by
        rw [one_div, ← Real.rpow_neg_one L]; ring
      _ = Real.exp (2 * C_sm) * L ^ ((3 - 2 * δ) * α - 1) := by
        rw [← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ Real.exp (2 * C_sm) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by nlinarith [hα.2])) (by positivity)
      _ = Real.exp (2 * C_sm) := mul_one _
  · set γ : ℝ := |phiParam δ| / Real.pi
    have hphi := phiParam_mem_Ioo hδ_half
    have hphi_neg : phiParam δ < 0 := lt_trans hphi.2 (by linarith)
    have habs_phi : |phiParam δ| < 2 * δ := by rw [abs_of_neg hphi_neg]; linarith [hphi.1]
    have hγ_nn : 0 ≤ 2 * γ := by positivity
    have h2γ_lt : 2 * γ < 1 / 3 := by
      dsimp only [γ]
      have h1 : 2 * (|phiParam δ| / Real.pi) < 4 * δ / Real.pi := by
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right Real.pi_pos]; linarith
      have h2 : 4 * δ / Real.pi < 1 / 3 := by
        rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      exact h1.trans h2
    have hterm_lg : ∀ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ L ^ α),
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) ≤
          Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) * (j : ℝ) ^ (-2 * γ) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj_gt : L ^ α < (j : ℝ) := lt_of_not_ge hj.2
      have hj_pos : (0 : ℝ) < (j : ℝ) := lt_trans (by positivity) hj_gt
      have hej_gt : Real.exp (1 / |ξ|) < Real.exp (j : ℝ) := by
        rw [hinv_ξ]; exact Real.exp_lt_exp.mpr hj_gt
      have hlg := (abs_le.mp (hlarge hδ_half hξ_mem hξ_pos.ne' hej_gt)).2
      rw [Real.log_exp] at hlg
      have hlog_inv : Real.log (1 / |ξ|) = α * Real.log L := by
        rw [hinv_ξ, Real.log_rpow hL_pos]
      have hlog_prod : Real.log (|ξ| * (j : ℝ)) = -α * Real.log L + Real.log (j : ℝ) := by
        rw [habs_ξ, Real.log_mul hξ_pos.ne' hj_pos.ne']
        dsimp only [ξ]
        rw [Real.log_rpow hL_pos]
      have h2R : 2 * primeReSum f₀ (Real.exp (j : ℝ)) ≤
          2 * C_lg + (2 * (1 - δ + γ) * α) * Real.log L + (-2 * γ) * Real.log (j : ℝ) := by
        dsimp only [γ] at hlog_inv hlog_prod ⊢
        rw [hlog_inv, hlog_prod] at hlg
        linarith
      calc
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
          ≤ Real.exp (2 * C_lg + (2 * (1 - δ + γ) * α) * Real.log L +
              (-2 * γ) * Real.log (j : ℝ)) := Real.exp_le_exp.mpr h2R
        _ = Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) * (j : ℝ) ^ (-2 * γ) := by
          rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hL_pos,
            Real.rpow_def_of_pos hj_pos, mul_comm (Real.log L), mul_comm (Real.log (j : ℝ))]
    have hsum_rpow : ∑ j ∈ Finset.Icc 1 ⌊L⌋₊, (j : ℝ) ^ (-2 * γ) ≤
        (3 / 2) * L ^ (1 - 2 * γ) := by
      calc
        ∑ j ∈ Finset.Icc 1 ⌊L⌋₊, (j : ℝ) ^ (-2 * γ)
          = ∑ j ∈ Finset.Icc 1 ⌊L⌋₊, (j : ℝ) ^ (-(2 * γ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show (-2 * γ : ℝ) = -(2 * γ) by ring]
        _ ≤ (1 / (1 - 2 * γ)) * (⌊L⌋₊ : ℝ) ^ (1 - 2 * γ) :=
            sum_Icc_rpow_neg_le hγ_nn (by linarith) ⌊L⌋₊
        _ ≤ (3 / 2) * L ^ (1 - 2 * γ) := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hL_pos.le)
            (by linarith)) (by positivity) (by norm_num)
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
    have hsum2 : ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ L ^ α),
        Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) ≤
        (3 / 2) * Real.exp (2 * C_lg) * (L ^ (2 * (1 - δ + γ) * α) * L ^ (1 - 2 * γ)) := by
      calc
        ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ L ^ α),
            Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
          ≤ ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ L ^ α),
              Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) * (j : ℝ) ^ (-2 * γ) :=
            Finset.sum_le_sum hterm_lg
        _ ≤ ∑ j ∈ Finset.Icc 1 ⌊L⌋₊,
              Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) * (j : ℝ) ^ (-2 * γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
        _ = Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) *
              ∑ j ∈ Finset.Icc 1 ⌊L⌋₊, (j : ℝ) ^ (-2 * γ) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (2 * C_lg) * L ^ (2 * (1 - δ + γ) * α) * ((3 / 2) * L ^ (1 - 2 * γ)) :=
          mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
        _ = (3 / 2) * Real.exp (2 * C_lg) * (L ^ (2 * (1 - δ + γ) * α) * L ^ (1 - 2 * γ)) := by
          ring
    calc
      (1 / L) * ∑ j ∈ (Finset.Icc 1 ⌊L⌋₊).filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ L ^ α),
          Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))
        ≤ (1 / L) * ((3 / 2) * Real.exp (2 * C_lg) *
            (L ^ (2 * (1 - δ + γ) * α) * L ^ (1 - 2 * γ))) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = (3 / 2) * Real.exp (2 * C_lg) *
            (L ^ (-1 : ℝ) * (L ^ (2 * (1 - δ + γ) * α) * L ^ (1 - 2 * γ))) := by
          rw [one_div, ← Real.rpow_neg_one L]; ring
      _ = (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * betaParam δ α) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        congr 2
        rw [betaParam_def]
        dsimp only [γ]
        ring

private lemma unit_phase_integral_le {C_M C_sm C_lg : ℝ}
    (hM : ∀ {P₀ z : ℝ}, P₀ ≤ z → 2 ≤ z →
      ∑ p ∈ Pretentious.primesInRange 0 P₀, 1 / (p : ℝ) ≤ Real.log (Real.log z) + C_M)
    (hsmall : ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      2 ≤ y → y ≤ Real.exp (1 / |ξ|) →
      |primeReSum (counterFunc ξ δ) y - (1 - δ) * Real.log (Real.log y)| ≤ C_sm)
    (hlarge : ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      Real.exp (1 / |ξ|) < y →
      |primeReSum (counterFunc ξ δ) y -
        ((1 - δ) * Real.log (1 / |ξ|) -
          (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log y))| ≤ C_lg)
    {x α δ P₀ C₁ : ℝ} {f : ArithmeticFunction ℂ}
    (hx_pos : 0 < x) (hlogx : Real.exp 2 ≤ Real.log x)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 12) (hα : α ∈ Set.Ioo (alpha0Param δ) (1 / 3))
    (hP₀ : P₀ ≤ Real.log x) (hf : IsOneBoundedCompMult f)
    (heq : ∀ p : ℕ, p.Prime → P₀ < (p : ℝ) → f p = counterFunc ((Real.log x) ^ (-α)) δ p)
    (hC₁ : 0 < C₁)
    (hint : IntegrableOn
      (fun v : ℝ ↦ ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / Real.log x)) (Set.Ioi 0) volume)
    (hcontra : ∀ Z : ℝ,
      Real.exp ((Real.log x) ^ ((1 + 2 * betaParam δ α) / 3)) < Z →
      Z ≤ x ^ (4 * Real.log (Real.log x)) →
      ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) Z‖ ≤
        C₁ * (1 + Real.exp (primeReSum f Z))) :
    let L : ℝ := Real.log x
    let LL : ℝ := Real.log L
    let β : ℝ := betaParam δ α
    (1 / L) * ∫ v in Set.Ioc (0 : ℝ) ((⌊L⌋₊ : ℝ) + 1),
      ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (Real.exp v)‖ ^ 2 *
        Real.exp (-2 * v / L) ≤
      64 + 36 * L ^ (2 * β) + 8 * C₁ ^ 2 +
        4 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
          (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β)) := by
  intro L LL β
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  let H : ℝ → ℝ := fun v ↦ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * v / L)
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := delta_mem_Ioo_half_of_lt_pi_div_twelve hδ0 hδpi
  have hβ_mem := betaParam_mem_Ioo hδ_half ⟨hα.1, by linarith [hα.2]⟩
  have hβ_pos : 0 < β := hβ_mem.1
  have hβ_lt1 : β < 1 := by linarith [hβ_mem.2, hα.2]
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  set N₁ : ℕ := ⌊L⌋₊
  set J₀ : ℝ := L ^ ((1 + 2 * β) / 3)
  set N₀ : ℕ := ⌊J₀⌋₊
  have hJ₀_ge1 : 1 ≤ J₀ := Real.one_le_rpow (by linarith) (by positivity)
  have hJ₀_lt_L : J₀ < L := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < L) (by linarith : (1 + 2 * β) / 3 < 1)
  have hN₀_le_N₁ : N₀ ≤ N₁ := Nat.floor_mono hJ₀_lt_L.le
  have hN₁_succ : ((N₁ + 1 : ℕ) : ℝ) = (N₁ : ℝ) + 1 := by push_cast; rfl
  rw [← hN₁_succ, setIntegral_Ioc_nat_sum (N₁ + 1) hint]
  have hseg : ∀ j ∈ Finset.range (N₁ + 1),
      ∫ v in Set.Ioc (j : ℝ) ((j : ℝ) + 1), H v ≤
        2 * ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 + 32 := by
    intro j _
    have hsub : Set.Ioc (j : ℝ) ((j : ℝ) + 1) ⊆ Set.Ioi 0 :=
      fun _ hv ↦ lt_of_le_of_lt (Nat.cast_nonneg j) hv.1
    have hint_c : IntegrableOn
        (fun _ : ℝ ↦ 2 * ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 + 32)
        (Set.Ioc (j : ℝ) ((j : ℝ) + 1)) volume :=
      MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := MeasureTheory.setIntegral_mono_on (hint.mono_set hsub) hint_c measurableSet_Ioc
      fun v hv ↦ by
        have hv_pos : 0 < v := lt_of_le_of_lt (Nat.cast_nonneg j) hv.1
        have hlip := norm_avgPartialSum_zeta_mul_sub_le_of_le_mul_exp hf.2
          (Real.one_le_exp (Nat.cast_nonneg j)) (Real.exp_le_exp.mpr hv.1.le)
          ((Real.exp_le_exp.mpr hv.2).trans_eq (by rw [Real.exp_add, mul_comm]))
        have htri : ‖avgPartialSum g (Real.exp v)‖ ≤
            ‖avgPartialSum g (Real.exp (j : ℝ))‖ + 4 := by
          have h1 := norm_sub_le (avgPartialSum g (Real.exp v) - avgPartialSum g (Real.exp (j : ℝ)))
            (-avgPartialSum g (Real.exp (j : ℝ)))
          rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
          linarith
        have hsq : ‖avgPartialSum g (Real.exp v)‖ ^ 2 ≤
            2 * ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 + 32 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖avgPartialSum g (Real.exp (j : ℝ))‖ - 4)]
        have hexp_v : Real.exp (-2 * v / L) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le)
        calc
          H v ≤ ‖avgPartialSum g (Real.exp v)‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hexp_v (sq_nonneg _)
          _ ≤ 2 * ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 + 32 := by linarith
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul,
      show ((j : ℝ) + 1) - (j : ℝ) = 1 by ring, one_mul] at hmono
    exact hmono
  have hsum_seg : ∑ j ∈ Finset.range (N₁ + 1), ∫ v in Set.Ioc (j : ℝ) ((j : ℝ) + 1), H v ≤
      32 * ((N₁ : ℝ) + 1) +
        2 * ∑ j ∈ Finset.Icc 0 N₁, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 := by
    have h1 := Finset.sum_le_sum hseg
    have hrange : Finset.range (N₁ + 1) = Finset.Icc 0 N₁ := by
      ext j; simp
    rw [hrange] at h1 ⊢
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    push_cast at h1
    linarith
  have hsplit_Icc : Finset.Icc 0 N₁ = Finset.Icc 0 N₀ ∪ Finset.Icc (N₀ + 1) N₁ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_Icc : Disjoint (Finset.Icc 0 N₀) (Finset.Icc (N₀ + 1) N₁) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_Icc, Finset.sum_union hdisj_Icc] at hsum_seg
  have hsmall_j : ∑ j ∈ Finset.Icc 0 N₀, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤
      18 * L * L ^ (2 * β) := by
    have hterm : ∀ j ∈ Finset.Icc 0 N₀, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤ 9 * J₀ ^ 2 := by
      intro j hj
      have hj_le : (j : ℝ) ≤ J₀ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by linarith))
      have hbd := norm_avgPartialSum_zeta_mul_le_two_add_log hf.2
        (Real.one_le_exp (Nat.cast_nonneg j))
      rw [Real.log_exp] at hbd
      have hbd' : ‖avgPartialSum g (Real.exp (j : ℝ))‖ ≤ 3 * J₀ := by linarith
      calc
        ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤ (3 * J₀) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd' 2
        _ = 9 * J₀ ^ 2 := by ring
    have hJ₀_cube : J₀ ^ 3 = L * L ^ (2 * β) := by
      dsimp only [J₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      have hexp_eq : (1 + 2 * β) / 3 * ((3 : ℕ) : ℝ) = 1 + 2 * β := by push_cast; ring
      rw [hexp_eq, Real.rpow_add hL_pos, Real.rpow_one]
    calc
      ∑ j ∈ Finset.Icc 0 N₀, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2
        ≤ ∑ _j ∈ Finset.Icc 0 N₀, 9 * J₀ ^ 2 := Finset.sum_le_sum hterm
      _ = ((N₀ + 1 : ℕ) : ℝ) * (9 * J₀ ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ (2 * J₀) * (9 * J₀ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hfl : (N₀ : ℝ) ≤ J₀ := Nat.floor_le (by linarith)
        push_cast; linarith
      _ = 18 * J₀ ^ 3 := by ring
      _ = 18 * L * L ^ (2 * β) := by rw [hJ₀_cube]; ring
  set f₀ := counterFunc (L ^ (-α)) δ
  have hlarge_j : ∑ j ∈ Finset.Icc (N₀ + 1) N₁, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤
      4 * C₁ ^ 2 * L + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
        ∑ j ∈ Finset.Icc 1 N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) := by
    have hsub1 : Finset.Icc (N₀ + 1) N₁ ⊆ Finset.Icc 1 N₁ :=
      fun j hj ↦ Finset.mem_Icc.mpr
        ⟨by have hlo := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
    have hterm : ∀ j ∈ Finset.Icc (N₀ + 1) N₁,
        ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤
          2 * C₁ ^ 2 + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
      have hJ₀_lt_j : J₀ < (j : ℝ) :=
        (Nat.lt_floor_add_one J₀).trans_le (by exact_mod_cast hj_lo)
      have hj_le_V : (j : ℝ) ≤ 4 * LL * L := by
        have hjL : (j : ℝ) ≤ L := (Nat.cast_le.mpr hj_hi).trans (Nat.floor_le hL_pos.le)
        nlinarith
      have hZ_lo : Real.exp J₀ < Real.exp (j : ℝ) := Real.exp_lt_exp.mpr hJ₀_lt_j
      have hZ_hi : Real.exp (j : ℝ) ≤ x ^ (4 * LL) := by
        rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (4 * LL) = 4 * LL * L by
          dsimp only [L]; ring]
        exact Real.exp_le_exp.mpr hj_le_V
      have hbd := hcontra (Real.exp (j : ℝ)) hZ_lo hZ_hi
      have hsq : ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2 ≤
          2 * C₁ ^ 2 * (1 + Real.exp (2 * primeReSum f (Real.exp (j : ℝ)))) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        have hexp2 : (Real.exp (primeReSum f (Real.exp (j : ℝ)))) ^ 2 =
            Real.exp (2 * primeReSum f (Real.exp (j : ℝ))) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : (C₁ * (1 + Real.exp (primeReSum f (Real.exp (j : ℝ))))) ^ 2 ≤
            2 * C₁ ^ 2 * (1 + (Real.exp (primeReSum f (Real.exp (j : ℝ)))) ^ 2) := by
          nlinarith [sq_nonneg (C₁ * (1 - Real.exp (primeReSum f (Real.exp (j : ℝ)))))]
        rw [hexp2] at h2
        exact h1.trans h2
      have hpert := (exp_two_primeReSum_perturbation_bounds hM hlogx hP₀ hδ_half hf heq
        (Real.exp (j : ℝ))).1
      dsimp only [f₀, LL, L] at hpert ⊢
      nlinarith
    calc
      ∑ j ∈ Finset.Icc (N₀ + 1) N₁, ‖avgPartialSum g (Real.exp (j : ℝ))‖ ^ 2
        ≤ ∑ j ∈ Finset.Icc (N₀ + 1) N₁,
            (2 * C₁ ^ 2 + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
              Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))) := Finset.sum_le_sum hterm
      _ = (∑ _j ∈ Finset.Icc (N₀ + 1) N₁, 2 * C₁ ^ 2) +
            2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
              ∑ j ∈ Finset.Icc (N₀ + 1) N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [← Finset.mul_sum]
      _ ≤ 4 * C₁ ^ 2 * L + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            ∑ j ∈ Finset.Icc 1 N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ))) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity)
            (by positivity))
          have hsub_all : Finset.Icc (N₀ + 1) N₁ ⊆ Finset.Icc 0 N₁ :=
            fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2⟩
          calc
            ∑ _j ∈ Finset.Icc (N₀ + 1) N₁, 2 * C₁ ^ 2
              ≤ ∑ _j ∈ Finset.Icc 0 N₁, 2 * C₁ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ by positivity
            _ = ((N₁ + 1 : ℕ) : ℝ) * (2 * C₁ ^ 2) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
            _ ≤ (2 * L) * (2 * C₁ ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hfl : (N₁ : ℝ) ≤ L := Nat.floor_le hL_pos.le
              push_cast; linarith
            _ = 4 * C₁ ^ 2 * L := by ring
  have hsum_f₀ := sum_counterFunc_exp_two_primeReSum_le hsmall hlarge hδ0 hδpi hα hlogx
  have hN₁_bound : (N₁ : ℝ) + 1 ≤ 2 * L := by
    have hfl : (N₁ : ℝ) ≤ L := Nat.floor_le hL_pos.le
    linarith
  calc
    (1 / L) * ∑ j ∈ Finset.range (N₁ + 1), ∫ v in Set.Ioc (j : ℝ) ((j : ℝ) + 1), H v
      ≤ (1 / L) * (32 * ((N₁ : ℝ) + 1) + 2 * (18 * L * L ^ (2 * β) +
          (4 * C₁ ^ 2 * L + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            ∑ j ∈ Finset.Icc 1 N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ ≤ (1 / L) * (32 * (2 * L) + 2 * (18 * L * L ^ (2 * β) +
          (4 * C₁ ^ 2 * L + 2 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            ∑ j ∈ Finset.Icc 1 N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))))) := by
        gcongr
    _ = 64 + 36 * L ^ (2 * β) + 8 * C₁ ^ 2 +
          4 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            ((1 / L) * ∑ j ∈ Finset.Icc 1 N₁, Real.exp (2 * primeReSum f₀ (Real.exp (j : ℝ)))) := by
        field_simp [hL_pos.ne']
        ring
    _ ≤ 64 + 36 * L ^ (2 * β) + 8 * C₁ ^ 2 +
          4 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β)) := by
        gcongr

/-! ### Conclusion Upgrade and Main Window Counterexample Theorems -/

private lemma upgrade_avgPartialSum_counterexample {C_d : ℝ}
    (hdist : ∀ {f : ℕ → ℂ}, (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) → ∀ {z : ℝ}, 2 ≤ z →
      Real.log z * Real.exp (-Pretentious.distanceSq f (Pretentious.archTwist 0) z) ≤
        C_d * Real.exp (∑ p ∈ Pretentious.primesInRange 0 z, (f p).re / (p : ℝ)))
    {f : ArithmeticFunction ℂ} (hf : IsOneBoundedCompMult f)
    {C x_star : ℝ} (hC : 0 < C) (hx_star : 2 ≤ x_star)
    (havg : ((C + 1) * max 1 C_d + 1) * (1 + Real.exp (primeReSum f x_star)) ≤
      ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x_star‖) :
    C * (1 + Real.exp (primeReSum f x_star)) ≤
      ‖avgPartialSum
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x_star‖ ∧
    C * (1 + Real.exp (primeReSum f x_star)) ≤ ‖logPartialSum f x_star‖ ∧
    C * (1 + Real.log x_star *
      Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2)) ≤
      ‖logPartialSum f x_star‖ := by
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  set M_d : ℝ := max 1 C_d
  set E : ℝ := Real.exp (primeReSum f x_star)
  have hE_pos : 0 < E := Real.exp_pos _
  have hMd_ge1 : 1 ≤ M_d := le_max_left 1 C_d
  have hMd_geC : C_d ≤ M_d := le_max_right 1 C_d
  have hC_le : C ≤ (C + 1) * M_d := by nlinarith
  have h1 : C * (1 + E) ≤ ‖avgPartialSum g x_star‖ := by
    calc
      C * (1 + E) ≤ ((C + 1) * M_d + 1) * (1 + E) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ‖avgPartialSum g x_star‖ := havg
  have hdiff := norm_logPartialSum_sub_avgPartialSum_le f hf.2 (by linarith : 1 ≤ x_star)
  have htri : ‖avgPartialSum g x_star‖ ≤ ‖logPartialSum f x_star‖ + 1 := by
    have ht := norm_sub_le (logPartialSum f x_star)
      (logPartialSum f x_star - avgPartialSum g x_star)
    rw [sub_sub_cancel] at ht
    linarith
  have hlog_ge : (C + 1) * M_d * (1 + E) ≤ ‖logPartialSum f x_star‖ := by nlinarith
  have h2 : C * (1 + E) ≤ ‖logPartialSum f x_star‖ :=
    (mul_le_mul_of_nonneg_right hC_le (by positivity)).trans hlog_ge
  have hsq : Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2 =
      Pretentious.distanceSq f (Pretentious.archTwist 0) x_star := by
    rw [Pretentious.distance_def, Pretentious.distanceSq_def]
    exact Pretentious.sq_distanceOn (fun p _ ↦ hf.2 p)
      (fun p _ ↦ Pretentious.norm_archTwist_le_one 0 p)
  have hmer := hdist (fun p _ ↦ hf.2 p) hx_star
  rw [← primeReSum_def, ← hsq] at hmer
  have h3 : C * (1 + Real.log x_star *
      Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2)) ≤
      ‖logPartialSum f x_star‖ := by
    have hinner : 1 + Real.log x_star *
        Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2) ≤
        M_d * (1 + E) := by
      dsimp only [E] at hMd_geC ⊢
      nlinarith
    have hnn_inner : 0 ≤ 1 + Real.log x_star *
        Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2) :=
      add_nonneg zero_le_one (mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le)
    calc
      C * (1 + Real.log x_star *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2))
        ≤ (C + 1) * (M_d * (1 + E)) :=
          mul_le_mul (by linarith) hinner hnn_inner (by positivity)
      _ = (C + 1) * M_d * (1 + E) := by ring
      _ ≤ ‖logPartialSum f x_star‖ := hlog_ge
  exact ⟨h1, h2, h3⟩

/-- **Perturbed Window Counterexample Theorem**: there exists an absolute threshold
$\delta_0 \in (0, 1/2]$ such that for all $\delta \in (0, \min(\delta_0, \pi / 12))$,
$\alpha \in (\alpha_0(\delta), 1 / 3)$, and $C > 0$, there exists $x_0 \ge e^e$ such that whenever
$x \ge x_0$, $P_0 \le \log x$, and $f \in \mathcal{F}$ agrees with
$f_{(\log x)^{-\alpha}, \delta}$ on all primes $p > P_0$, there is a scale
$x^\ast \in (\exp((\log x)^{(1 + 2\beta(\delta, \alpha))/3}), x^{4 \log\log x}]$ at which
$\tilde{M}_{1 \ast f}(x^\ast)$ and $L_f(x^\ast)$ exceed $C(1 + \exp(\mathcal{R}_f(x^\ast)))$ and
$C(1 + (\log x^\ast)\exp(-\mathbb{D}(f, 1; x^\ast)^2))$. -/
theorem exists_perturbed_window_counterexample :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧
      ∀ {δ α : ℝ},
        δ ∈ Set.Ioo (0 : ℝ) (min δ₀ (Real.pi / 12)) →
        α ∈ Set.Ioo (alpha0Param δ) (1 / 3) →
        ∀ {C : ℝ}, 0 < C →
          ∃ x₀ : ℝ, Real.exp (Real.exp 1) ≤ x₀ ∧
            ∀ {x P₀ : ℝ} {f : ArithmeticFunction ℂ},
              x₀ ≤ x → P₀ ≤ Real.log x → IsOneBoundedCompMult f →
              (∀ p : ℕ, p.Prime → P₀ < (p : ℝ) →
                f p = counterFunc ((Real.log x) ^ (-α)) δ p) →
              ∃ x_star : ℝ,
                Real.exp ((Real.log x) ^ ((1 + 2 * betaParam δ α) / 3)) < x_star ∧
                x_star ≤ x ^ (4 * Real.log (Real.log x)) ∧
                C * (1 + Real.exp (primeReSum f x_star)) ≤
                  ‖avgPartialSum
                    (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
                    x_star‖ ∧
                C * (1 + Real.exp (primeReSum f x_star)) ≤
                  ‖logPartialSum f x_star‖ ∧
                C * (1 + Real.log x_star *
                  Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2)) ≤
                  ‖logPartialSum f x_star‖ := by
  obtain ⟨c_pk, δ₀', C_pk', x_pk, hc_pk, hδ₀', hC_pk', _, hpeak⟩ :=
    exists_LSeries_mul_riemannZeta_peak_perturbed
  obtain ⟨c_sh, _, hc_sh, _, hshift⟩ := Pretentious.exists_norm_LSeries_zeta_mul_shift_bounds
  obtain ⟨c_L, _, hc_L, _, hLbd⟩ :=
    Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative
  obtain ⟨_, C_d, _, hC_d, hdist⟩ := Pretentious.exists_log_mul_exp_neg_distanceSq_bounds
  obtain ⟨C_M, hC_M, hM⟩ := exists_sum_primesInRange_one_div_le
  obtain ⟨C_sm, hC_sm, hsmall⟩ := exists_primeReSum_counterFunc_small_range
  obtain ⟨C_lg, hC_lg, hlarge⟩ := exists_primeReSum_counterFunc_large_range
  obtain ⟨C_R, hC_R, hasymp⟩ := exists_primeReSum_counterFunc_rpow_asymptotic
  set δ₀ : ℝ := min δ₀' (1 / 2)
  refine ⟨δ₀, lt_min hδ₀' (by norm_num), min_le_right _ _, fun {δ α} hδ hα {C} hC ↦ ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδpi : δ < Real.pi / 12 := hδ.2.trans_le (min_le_right _ _)
  have hδ_pk : δ ∈ Set.Ioo (0 : ℝ) δ₀' :=
    ⟨hδ0, hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := delta_mem_Ioo_half_of_lt_pi_div_twelve hδ0 hδpi
  have hα_pos : 0 < α := (alpha0Param_mem_Ioo hδ_half).1.trans hα.1
  have hα_half : α ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hα_pos, by linarith [hα.2]⟩
  have hα_one : α ∈ Set.Ioo (alpha0Param δ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  set β : ℝ := betaParam δ α
  have hβ_mem := betaParam_mem_Ioo hδ_half hα_one
  have hβ_pos : 0 < β := hβ_mem.1
  have hβ_lt1 : β < 1 := by linarith [hβ_mem.2, hα.2]
  set C₁ : ℝ := (C + 1) * max 1 C_d + 1
  have hC₁ : 0 < C₁ := by positivity
  set c_lhs : ℝ := c_sh ^ 2 * (C_pk' * c_L) ^ 2 / (8 * Real.pi)
  have hc_lhs : 0 < c_lhs := by positivity
  set A₀ : ℝ := Real.exp (2 * C_R) * Real.exp (4 * C_M)
  have hA₀ : 0 < A₀ := by positivity
  set K_rhs : ℝ :=
    (107 + 8 * C₁ ^ 2 + 8 * C₁ ^ 2 +
      4 * C₁ ^ 2 * Real.exp (4 * C_M) *
        (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg))) * A₀ +
      128 * Real.exp 30 * C₁ ^ 2
  have hK_rhs : 0 < K_rhs := by positivity
  set η : ℝ := c_pk * δ / 16
  have hη : 0 < η := by positivity
  set M₀ : ℝ := K_rhs * (1 / η) ^ 16 / c_lhs + 1
  have hM₀_pos : 0 < K_rhs * (1 / η) ^ 16 / c_lhs := by positivity
  have hM₀ : 1 < M₀ := by dsimp only [M₀]; linarith
  set x₀ : ℝ := max (max x_pk (Real.exp (Real.exp 2))) (Real.exp (M₀ ^ (1 / (c_pk * δ))))
  have hx₀_ge_ee : Real.exp (Real.exp 1) ≤ x₀ := by
    have he12 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 2) :=
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))
    exact he12.trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨x₀, hx₀_ge_ee, fun {x P₀ f} hx hP₀ hf heq ↦ ?_⟩
  have hx_pk_le : x_pk ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_ee2 : Real.exp (Real.exp 2) ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_M₀ : Real.exp (M₀ ^ (1 / (c_pk * δ))) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx_ee2
  set L : ℝ := Real.log x
  set LL : ℝ := Real.log L
  have hlogx : Real.exp 2 ≤ L := by
    dsimp only [L]; rw [← Real.log_exp (Real.exp 2)]
    exact Real.log_le_log (Real.exp_pos _) hx_ee2
  have hL_ge4 : 4 ≤ L := exp_two_ge_four.trans hlogx
  have hL_pos : 0 < L := by linarith
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogx
  have hLL_ge1 : 1 ≤ LL := by linarith
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  suffices hex : ∃ x_star : ℝ,
      Real.exp (L ^ ((1 + 2 * β) / 3)) < x_star ∧
      x_star ≤ x ^ (4 * LL) ∧
      C₁ * (1 + Real.exp (primeReSum f x_star)) ≤ ‖avgPartialSum g x_star‖ by
    rcases hex with ⟨x_star, hlo, hhi, havg⟩
    have hJ₀_ge1 : 1 ≤ L ^ ((1 + 2 * β) / 3) := Real.one_le_rpow (by linarith) (by positivity)
    have hx_star_ge2 : 2 ≤ x_star := by
      linarith [Real.exp_le_exp.mpr hJ₀_ge1, Real.add_one_le_exp (1 : ℝ), hlo]
    obtain ⟨hc1, hc2, hc3⟩ := upgrade_avgPartialSum_counterexample
      (fun {_} hfp {_} hz ↦ (hdist hfp hz).2) hf hC hx_star_ge2 havg
    exact ⟨x_star, hlo, hhi, hc1, hc2, hc3⟩
  by_contra hno
  push Not at hno
  have hcontra : ∀ Z : ℝ, Real.exp (L ^ ((1 + 2 * β) / 3)) < Z → Z ≤ x ^ (4 * LL) →
      ‖avgPartialSum g Z‖ ≤ C₁ * (1 + Real.exp (primeReSum f Z)) :=
    fun Z h1 h2 ↦ (hno Z h1 h2).le
  obtain ⟨hint_H, hpl_lo⟩ := plancherel_peak_lower_bound hC_pk' hc_sh hc_L hpeak
    (fun {_} hcm hbd {_} hx3 {_ _} htξ ↦ (hshift hcm hbd hx3 htξ).1)
    (fun {_} hcm hbd t {_} hx3 ↦ (hLbd hcm hbd t hx3).1)
    hx_pk_le hx_pos hlogx hα_half hδ_pk hP₀ hf heq
  have htail := tail_phase_integral_le hf hlogx hint_H
  have hmid := mid_phase_integral_le hf hx_pos hlogx hβ_lt1 hC₁ hint_H hcontra
  have hunit := unit_phase_integral_le hM hsmall hlarge hx_pos hlogx hδ0 hδpi hα hP₀ hf heq hC₁
    hint_H hcontra
  clear hpeak hshift hLbd hdist hsmall hlarge hcontra
  have hA_le_V : (⌊L⌋₊ : ℝ) + 1 ≤ 4 * LL * L := by
    have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL_pos.le
    have h8L : 8 * L ≤ 4 * LL * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    linarith
  have hsplit := setIntegral_Ioi_split_three (a := (⌊L⌋₊ : ℝ) + 1) (b := 4 * LL * L)
    (by positivity) hA_le_V hint_H
  set E_x : ℝ := Real.exp (2 * primeReSum f x)
  have hEx_pos : 0 < E_x := Real.exp_pos _
  have hx_gt_e1 : Real.exp 1 < x := by
    rw [← Real.exp_log hx_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hL2β_le : L ^ (2 * β) ≤ A₀ * LL ^ 4 * E_x := by
    have has := (abs_le.mp (hasymp hδ_half hα_one hx_gt_e1)).1
    have hpert_x := (exp_two_primeReSum_perturbation_bounds hM hlogx hP₀ hδ_half hf heq x).2
    have h2β : 2 * β * LL ≤ 2 * C_R + 2 * primeReSum (counterFunc (L ^ (-α)) δ) x := by
      dsimp only [β, LL, L]; linarith
    calc
      L ^ (2 * β) = Real.exp (2 * β * LL) := by
        dsimp only [LL]; rw [Real.rpow_def_of_pos hL_pos, mul_comm]
      _ ≤ Real.exp (2 * C_R + 2 * primeReSum (counterFunc (L ^ (-α)) δ) x) :=
        Real.exp_le_exp.mpr h2β
      _ = Real.exp (2 * C_R) * Real.exp (2 * primeReSum (counterFunc (L ^ (-α)) δ) x) :=
        Real.exp_add _ _
      _ ≤ Real.exp (2 * C_R) * (Real.exp (4 * C_M) * LL ^ 4 * E_x) :=
        mul_le_mul_of_nonneg_left hpert_x (by positivity)
      _ = A₀ * LL ^ 4 * E_x := by dsimp only [A₀]; ring
  clear hasymp hM heq
  have h1_le_L2β : 1 ≤ L ^ (2 * β) := Real.one_le_rpow (by linarith) (by positivity)
  have h1_le_Ex : 1 ≤ A₀ * LL ^ 4 * E_x := h1_le_L2β.trans hL2β_le
  have hLL_pows : ∀ {k m : ℕ}, k ≤ m → LL ^ k ≤ LL ^ m :=
    fun hkm ↦ pow_le_pow_right₀ hLL_ge1 hkm
  have hLL4_8 : LL ^ 4 ≤ LL ^ 8 := hLL_pows (by norm_num)
  have hLL5_8 : LL ^ 5 ≤ LL ^ 8 := hLL_pows (by norm_num)
  have hLL3_8 : LL ^ 3 ≤ LL ^ 8 := hLL_pows (by norm_num)
  have hA₀8 : A₀ * LL ^ 4 * E_x ≤ A₀ * LL ^ 8 * E_x := by
    calc
      A₀ * LL ^ 4 * E_x = A₀ * E_x * LL ^ 4 := by ring
      _ ≤ A₀ * E_x * LL ^ 8 := mul_le_mul_of_nonneg_left hLL4_8 (by positivity)
      _ = A₀ * LL ^ 8 * E_x := by ring
  have h1_le_Ex8 : 1 ≤ A₀ * LL ^ 8 * E_x := h1_le_Ex.trans hA₀8
  have hL2β_le8 : L ^ (2 * β) ≤ A₀ * LL ^ 8 * E_x := hL2β_le.trans hA₀8
  have hrhs_tot :
      (1 / L) * ∫ v in Set.Ioi (0 : ℝ),
        ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * v / L) ≤
      K_rhs * LL ^ 8 * E_x := by
    rw [hsplit, mul_add, mul_add]
    have hu_le :
        64 + 36 * L ^ (2 * β) + 8 * C₁ ^ 2 +
          4 * C₁ ^ 2 * Real.exp (4 * C_M) * LL ^ 4 *
            (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β)) ≤
        (64 + 36 + 8 * C₁ ^ 2 +
          4 * C₁ ^ 2 * Real.exp (4 * C_M) *
            (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg))) * A₀ * LL ^ 8 * E_x := by
      have h_a : (64 : ℝ) ≤ 64 * (A₀ * LL ^ 8 * E_x) :=
        le_mul_of_one_le_right (by norm_num) h1_le_Ex8
      have h_b : 36 * L ^ (2 * β) ≤ 36 * (A₀ * LL ^ 8 * E_x) :=
        mul_le_mul_of_nonneg_left hL2β_le8 (by norm_num)
      have h_c : 8 * C₁ ^ 2 ≤ 8 * C₁ ^ 2 * (A₀ * LL ^ 8 * E_x) :=
        le_mul_of_one_le_right (by positivity) h1_le_Ex8
      have h_d : LL ^ 4 * (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β)) ≤
          (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg)) * A₀ * LL ^ 8 * E_x := by
        have hinner : Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β) ≤
            (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg)) * (A₀ * LL ^ 4 * E_x) := by
          rw [add_mul]
          exact add_le_add (le_mul_of_one_le_right (by positivity) h1_le_Ex)
            (mul_le_mul_of_nonneg_left hL2β_le (by positivity))
        calc
          LL ^ 4 * (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg) * L ^ (2 * β))
            ≤ LL ^ 4 * ((Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg)) *
                (A₀ * LL ^ 4 * E_x)) := mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = (Real.exp (2 * C_sm) + (3 / 2) * Real.exp (2 * C_lg)) * A₀ * LL ^ 8 * E_x := by ring
      have h_d' := mul_le_mul_of_nonneg_left h_d
        (show 0 ≤ 4 * C₁ ^ 2 * Real.exp (4 * C_M) by positivity)
      linarith
    have hm_le : 8 * LL * C₁ ^ 2 * (1 + 16 * Real.exp 30 * LL ^ 2 * E_x) ≤
        (8 * C₁ ^ 2 * A₀ + 128 * Real.exp 30 * C₁ ^ 2) * LL ^ 8 * E_x := by
      have hm1 : 8 * LL * C₁ ^ 2 ≤ 8 * C₁ ^ 2 * A₀ * LL ^ 8 * E_x := by
        calc
          8 * LL * C₁ ^ 2 ≤ 8 * LL * C₁ ^ 2 * (A₀ * LL ^ 4 * E_x) :=
            le_mul_of_one_le_right (by positivity) h1_le_Ex
          _ = 8 * C₁ ^ 2 * A₀ * E_x * LL ^ 5 := by ring
          _ ≤ 8 * C₁ ^ 2 * A₀ * E_x * LL ^ 8 :=
            mul_le_mul_of_nonneg_left hLL5_8 (by positivity)
          _ = 8 * C₁ ^ 2 * A₀ * LL ^ 8 * E_x := by ring
      have hm2 : 8 * LL * C₁ ^ 2 * (16 * Real.exp 30 * LL ^ 2 * E_x) ≤
          128 * Real.exp 30 * C₁ ^ 2 * LL ^ 8 * E_x := by
        calc
          8 * LL * C₁ ^ 2 * (16 * Real.exp 30 * LL ^ 2 * E_x)
            = 128 * Real.exp 30 * C₁ ^ 2 * E_x * LL ^ 3 := by ring
          _ ≤ 128 * Real.exp 30 * C₁ ^ 2 * E_x * LL ^ 8 :=
            mul_le_mul_of_nonneg_left hLL3_8 (by positivity)
          _ = 128 * Real.exp 30 * C₁ ^ 2 * LL ^ 8 * E_x := by ring
      linarith
    have ht_le : (7 : ℝ) ≤ 7 * (A₀ * LL ^ 8 * E_x) :=
      le_mul_of_one_le_right (by norm_num) h1_le_Ex8
    dsimp only [L, LL, β, g] at htail hmid hunit hu_le hm_le ht_le ⊢
    exact (add_le_add (add_le_add (hunit.trans hu_le) (hmid.trans hm_le))
      (htail.trans ht_le)).trans_eq (by dsimp only [K_rhs]; ring)
  have hcomb : c_lhs * L ^ (2 * c_pk * δ) ≤ K_rhs * LL ^ 16 := by
    have h1 := hpl_lo.trans hrhs_tot
    have hpos : 0 < LL ^ 8 := by positivity
    have h2 : c_lhs * (L ^ (2 * c_pk * δ) / LL ^ 8) ≤ K_rhs * LL ^ 8 :=
      le_of_mul_le_mul_right h1 hEx_pos
    rw [← mul_div_assoc, div_le_iff₀ hpos] at h2
    calc
      c_lhs * L ^ (2 * c_pk * δ) ≤ K_rhs * LL ^ 8 * LL ^ 8 := h2
      _ = K_rhs * LL ^ 16 := by ring
  have hLL16_lt : K_rhs * LL ^ 16 < K_rhs * (1 / η) ^ 16 * L ^ (c_pk * δ) := by
    have hlt := log_pow_sixteen_lt_rpow (L := L) (η := η) (by linarith) hη
    have hexp_eq : 16 * η = c_pk * δ := by dsimp only [η]; ring
    rw [hexp_eq] at hlt
    calc
      K_rhs * LL ^ 16 < K_rhs * ((1 / η) ^ 16 * L ^ (c_pk * δ)) :=
        mul_lt_mul_of_pos_left hlt hK_rhs
      _ = K_rhs * (1 / η) ^ 16 * L ^ (c_pk * δ) := by ring
  have hL_ge_M₀ : M₀ ≤ L ^ (c_pk * δ) := by
    have hlog_ge : M₀ ^ (1 / (c_pk * δ)) ≤ L := by
      dsimp only [L]; rw [← Real.log_exp (M₀ ^ (1 / (c_pk * δ)))]
      exact Real.log_le_log (Real.exp_pos _) hx_M₀
    have hrp := Real.rpow_le_rpow (by positivity) hlog_ge (mul_pos hc_pk hδ0).le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (mul_pos hc_pk hδ0).ne',
      Real.rpow_one] at hrp
    exact hrp
  have hM₀_gt : K_rhs * (1 / η) ^ 16 < c_lhs * L ^ (c_pk * δ) := by
    have hgt : K_rhs * (1 / η) ^ 16 / c_lhs < M₀ := by dsimp only [M₀]; linarith
    have hgt' := hgt.trans_le hL_ge_M₀
    rwa [div_lt_iff₀ hc_lhs, mul_comm _ c_lhs] at hgt'
  have hcontra_final : K_rhs * (1 / η) ^ 16 * L ^ (c_pk * δ) < c_lhs * L ^ (2 * c_pk * δ) := by
    have hpos_L : 0 < L ^ (c_pk * δ) := Real.rpow_pos_of_pos hL_pos _
    calc
      K_rhs * (1 / η) ^ 16 * L ^ (c_pk * δ)
        < (c_lhs * L ^ (c_pk * δ)) * L ^ (c_pk * δ) :=
          mul_lt_mul_of_pos_right hM₀_gt hpos_L
      _ = c_lhs * (L ^ (c_pk * δ) * L ^ (c_pk * δ)) := by ring
      _ = c_lhs * L ^ (2 * c_pk * δ) := by
        rw [← Real.rpow_add hL_pos]; congr 2; ring
  linarith

/-- **Unperturbed Window Counterexample (`rem:counter`)**: specialization of
`exists_perturbed_window_counterexample` to $f = f_{(\log x)^{-\alpha}, \delta}$ with $P_0 = 1$,
giving a scale $x^\ast \in (\exp((\log x)^{(1 + 2\beta(\delta, \alpha))/3}), x^{4 \log\log x}]$ at
which both Goldmakher's bound and its averaged convolution bound fail for every $x \ge x_0(C)$. -/
theorem exists_window_counterexample_counterFunc :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧
      ∀ {δ α : ℝ},
        δ ∈ Set.Ioo (0 : ℝ) (min δ₀ (Real.pi / 12)) →
        α ∈ Set.Ioo (alpha0Param δ) (1 / 3) →
        ∀ {C : ℝ}, 0 < C →
          ∃ x₀ : ℝ, Real.exp (Real.exp 1) ≤ x₀ ∧
            ∀ {x : ℝ}, x₀ ≤ x →
              let f := counterFunc ((Real.log x) ^ (-α)) δ
              ∃ x_star : ℝ,
                Real.exp ((Real.log x) ^ ((1 + 2 * betaParam δ α) / 3)) < x_star ∧
                x_star ≤ x ^ (4 * Real.log (Real.log x)) ∧
                C * (1 + Real.exp (primeReSum f x_star)) ≤
                  ‖avgPartialSum
                    (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
                    x_star‖ ∧
                C * (1 + Real.exp (primeReSum f x_star)) ≤
                  ‖logPartialSum f x_star‖ ∧
                C * (1 + Real.log x_star *
                  Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2)) ≤
                  ‖logPartialSum f x_star‖ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hpert⟩ := exists_perturbed_window_counterexample
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, fun {δ α} hδ hα {C} hC ↦ ?_⟩
  obtain ⟨x₀, hx₀_ge, hstep⟩ := hpert hδ hα hC
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    delta_mem_Ioo_half_of_lt_pi_div_twelve hδ.1 (hδ.2.trans_le (min_le_right _ _))
  refine ⟨x₀, hx₀_ge, fun {x} hx ↦ ?_⟩
  intro f
  have hx_ge_ee : Real.exp (Real.exp 1) ≤ x := hx₀_ge.trans hx
  have h1_le_logx : (1 : ℝ) ≤ Real.log x := by
    have he1 : Real.exp 1 ≤ x :=
      (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)).trans hx_ge_ee
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he1
  exact hstep hx h1_le_logx (isOneBoundedCompMult_counterFunc ((Real.log x) ^ (-α)) hδ_half)
    fun _ _ _ ↦ rfl

end Papers.arxiv_2605_29111
