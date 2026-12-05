module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_06068.PrimeIntegral

/-!
# Sum-to-Integral Comparisons for $m \log m \, e^{-\eta m \log m}$

This module establishes the unimodality, sum-to-integral comparison inequalities, and asymptotic
equivalence for
$\sum_{m=0}^\infty m \log m \, e^{-\eta m \log m}$ as $\eta \to 0^+$ used in Section 5 of
Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function*
(`arXiv:2606.06068v1`).

## Main declarations

- `Papers.arxiv_2606_06068.exists_mul_log_eq_inv`
- `Papers.arxiv_2606_06068.mul_log_exp_monotone_antitone_bounds`
- `Papers.arxiv_2606_06068.eventually_tsum_mul_log_exp_le_integral_add`
- `Papers.arxiv_2606_06068.eventually_integral_sub_le_tsum_mul_log_exp`
- `Papers.arxiv_2606_06068.tsum_mul_log_exp_isEquivalent`

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 5 (lines 570–597):
  sum-to-integral comparisons.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

private lemma tendsto_log_div_rpow_one_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h

private lemma tendsto_inv_one_div_atTop :
    Tendsto (fun η : ℝ ↦ 1 / η) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private lemma tendsto_log_inv_atTop :
    Tendsto (fun η : ℝ ↦ Real.log (1 / η)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_one_div_atTop

/-- Existence of the maximizer $b > 1$ satisfying $b \log b = 1 / \eta$ for $\eta > 0$. -/
theorem exists_mul_log_eq_inv {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 1 < b ∧ b * Real.log b = 1 / η := by
  let u : ℝ → ℝ := fun x ↦ x * Real.log x
  let B : ℝ := max (Real.exp 1) (1 / η)
  have hB_ge_e : Real.exp 1 ≤ B := le_max_left _ _
  have hB_ge_inv : 1 / η ≤ B := le_max_right _ _
  have h1_le_B : 1 ≤ B := le_trans (by linarith [Real.exp_one_gt_two]) hB_ge_e
  have hu_cont : ContinuousOn u (Icc 1 B) :=
    continuousOn_id.mul
      (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne')
  have hu1 : u 1 = 0 := by simp [u]
  have huB : 1 / η ≤ u B := by
    have hlogB : 1 ≤ Real.log B := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hB_ge_e
    have hB_pos : 0 ≤ B := zero_le_one.trans h1_le_B
    calc 1 / η ≤ B := hB_ge_inv
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * Real.log B := mul_le_mul_of_nonneg_left hlogB hB_pos
  obtain ⟨b, hb_mem, hb_eq⟩ :=
    intermediate_value_Icc h1_le_B hu_cont ⟨by rw [hu1]; positivity, huB⟩
  refine ⟨b, lt_of_le_of_ne hb_mem.1 ?_, hb_eq⟩
  intro hb1
  rw [← hb1, hu1] at hb_eq
  exact (one_div_pos.mpr hη).ne hb_eq

/-- Monotonicity on $[1, b]$, antitonicity on $[b, \infty)$, peak bound, and summability for
$x \log x \, e^{-\eta x \log x}$. -/
theorem mul_log_exp_monotone_antitone_bounds {η b : ℝ} (hη : 0 < η) (hb1 : 1 < b)
    (hb_eq : b * Real.log b = 1 / η) :
    MonotoneOn (fun x : ℝ ↦ x * Real.log x * Real.exp (-η * x * Real.log x)) (Icc 1 b) ∧
      AntitoneOn (fun x : ℝ ↦ x * Real.log x * Real.exp (-η * x * Real.log x)) (Ici b) ∧
      (∀ x : ℝ, 1 ≤ x →
        x * Real.log x * Real.exp (-η * x * Real.log x) ≤ 1 / (η * Real.exp 1)) ∧
      Summable (fun m : ℕ ↦ (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log x * Real.exp (-η * x * Real.log x)
  let f' : ℝ → ℝ :=
    fun x ↦ (Real.log x + 1) * (1 - η * (x * Real.log x)) * Real.exp (-η * x * Real.log x)
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have hdu : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-η * t * Real.log t))
        (Real.exp (-η * x * Real.log x) * (-η * (1 * Real.log x + x * x⁻¹))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -η * (t * Real.log t))
          (-η * (1 * Real.log x + x * x⁻¹)) x := hdu.const_mul (-η)
      have heq_fn : (fun t : ℝ ↦ Real.exp (-η * (t * Real.log t))) =
          fun t : ℝ ↦ Real.exp (-η * t * Real.log t) := by
        ext t
        ring_nf
      rw [← heq_fn]
      simpa only [mul_assoc] using hlin.exp
    refine (hdu.mul hd_exp).congr_deriv ?_
    have hx_ne : x ≠ 0 := hx.ne'
    dsimp only [f']
    rw [mul_inv_cancel₀ hx_ne]
    ring
  have hu_strict : StrictMonoOn (fun x : ℝ ↦ x * Real.log x) (Ici 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x : ℝ ↦ 1 * Real.log x + x * x⁻¹)
      (convex_Ici 1) ?_ ?_ ?_
    · exact continuousOn_id.mul
        (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx).ne')
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx)
      exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')).hasDerivWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [one_mul, mul_inv_cancel₀ hx_pos.ne']
      linarith [Real.log_nonneg hx1]
  have hmono : MonotoneOn f (Icc 1 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 1 b) ?_ ?_ ?_
    · intro x hx
      exact (hf_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc 1 b := interior_subset hx
      exact (hf_deriv x (lt_of_lt_of_le zero_lt_one hx_mem.1)).hasDerivWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc 1 b := interior_subset hx
      have hux_le : x * Real.log x ≤ 1 / η := by
        rw [← hb_eq]
        exact hu_strict.monotoneOn hx_mem.1 hb1.le hx_mem.2
      have h1_sub : 0 ≤ 1 - η * (x * Real.log x) := by
        have := (le_div_iff₀' hη).mp hux_le
        linarith
      have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx_mem.1]
      exact mul_nonneg (mul_nonneg hlog_nn h1_sub) (Real.exp_pos _).le
  have hanti : AntitoneOn f (Ici b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici b) ?_ ?_ ?_
    · intro x hx
      exact (hf_deriv x (zero_lt_one.trans (hb1.trans_le hx))).continuousAt.continuousWithinAt
    · intro x hx
      have hx_mem : b ≤ x := interior_subset hx
      exact (hf_deriv x (zero_lt_one.trans (hb1.trans_le hx_mem))).hasDerivWithinAt
    · intro x hx
      have hx_mem : b ≤ x := interior_subset hx
      have hux_ge : 1 / η ≤ x * Real.log x := by
        rw [← hb_eq]
        exact hu_strict.monotoneOn hb1.le (hb1.le.trans hx_mem) hx_mem
      have h1_sub : 1 - η * (x * Real.log x) ≤ 0 := by
        have := (div_le_iff₀' hη).mp hux_ge
        linarith
      have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg (hb1.le.trans hx_mem)]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hlog_nn h1_sub) (Real.exp_pos _).le
  have hmax : ∀ x : ℝ, 1 ≤ x → f x ≤ 1 / (η * Real.exp 1) := by
    intro x hx
    have hfb : f b = 1 / (η * Real.exp 1) := by
      dsimp only [f]
      have h1 : -η * b * Real.log b = -(η * (b * Real.log b)) := by ring
      rw [h1, hb_eq, mul_one_div_cancel hη.ne', Real.exp_neg]
      field_simp [hη.ne', (Real.exp_pos 1).ne']
    rw [← hfb]
    rcases le_total x b with hxb | hbx
    · exact hmono ⟨hx, hxb⟩ ⟨hb1.le, le_rfl⟩ hxb
    · exact hanti (le_refl b) hbx hbx
  have hsum : Summable (fun m : ℕ ↦ f m) := by
    let N : ℕ := ⌈b⌉₊ + 1
    have hbN : b ≤ (N : ℝ) := by
      dsimp only [N]
      push_cast
      linarith [Nat.le_ceil b]
    have h1N : 1 ≤ (N : ℝ) := hb1.le.trans hbN
    refine AntitoneOn.summable_of_integrableOn_Ioi (N := N) (hanti.mono (Ici_subset_Ici.mpr hbN))
      (integrableOn_mul_log_exp_Ioi hη h1N) fun t ht ↦ ?_
    have ht1 : 1 < t := lt_of_le_of_lt h1N ht
    exact mul_nonneg (mul_nonneg (zero_lt_one.trans ht1).le (Real.log_nonneg ht1.le))
      (Real.exp_pos _).le
  exact ⟨hmono, hanti, hmax, hsum⟩

private lemma tendsto_mul_log_inv_nhdsGT_zero :
    Tendsto (fun η : ℝ ↦ η * Real.log (1 / η)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_log_div_rpow_one_atTop.comp tendsto_inv_one_div_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη_pos : 0 < η := hη
  dsimp only [Function.comp_apply]
  field_simp [hη_pos.ne']

/-- **Sum-to-integral upper bound**: for every $\xi > 0$, eventually as
$\eta \to 0^+$,
$\sum_{m=0}^\infty m \log m \, e^{-\eta m \log m} \le
\int_1^\infty x \log x \, e^{-\eta x \log x} \, dx + \frac{\xi}{\eta^2 \log(1 / \eta)}$. -/
theorem eventually_tsum_mul_log_exp_le_integral_add {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) ≤
        (∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x)) +
          ξ / (η ^ 2 * Real.log (1 / η)) := by
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * Real.log 2)),
    tendsto_log_inv_atTop.eventually_gt_atTop 1,
    tendsto_mul_log_inv_nhdsGT_zero.eventually
      (Iic_mem_nhds (half_pos (mul_pos hξ (Real.exp_pos 1))))]
    with η hη hη_small hlog_gt1 herr
  have hη_pos : 0 < η := hη
  have hlog_pos : 0 < Real.log (1 / η) := zero_lt_one.trans hlog_gt1
  obtain ⟨b, hb1, hb_eq⟩ := exists_mul_log_eq_inv hη_pos
  obtain ⟨hmono, hanti, hmax, hsum⟩ := mul_log_exp_monotone_antitone_bounds hη_pos hb1 hb_eq
  let f : ℝ → ℝ := fun x ↦ x * Real.log x * Real.exp (-η * x * Real.log x)
  have hb_gt2 : 2 < b := by
    by_contra! hb_le2
    have hub : b * Real.log b ≤ 2 * Real.log 2 :=
      mul_le_mul hb_le2 (Real.log_le_log (zero_lt_one.trans hb1) hb_le2)
        (Real.log_nonneg hb1.le) two_pos.le
    rw [hb_eq] at hub
    have hlt := hη_small.2
    have hgt : 2 * Real.log 2 < 1 / η :=
      (lt_div_iff₀ hη_pos).mpr
        ((lt_div_iff₀' (mul_pos two_pos (Real.log_pos one_lt_two))).mp hlt)
    linarith
  let K : ℕ := ⌊b⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor hb_gt2.le
  have hK_le_b : (K : ℝ) ≤ b := Nat.floor_le (zero_lt_one.trans hb1).le
  have hb_lt_Kp1 : b < ((K + 1 : ℕ) : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one b
  have htsum_split :
      (∑' m : ℕ, f m) =
        (∑ m ∈ Finset.range K, f m) + f K + f (K + 1 : ℕ) +
          ∑' n : ℕ, f (n + (K + 1) + 1 : ℕ) := by
    have h1 := (hsum.sum_add_tsum_nat_add (K + 2)).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
    have hshift : (∑' i : ℕ, f (i + (K + 2) : ℕ)) = ∑' n : ℕ, f (n + (K + 1) + 1 : ℕ) :=
      tsum_congr fun n ↦ by rw [show n + (K + 2) = n + (K + 1) + 1 by omega]
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hsum_left : ∑ m ∈ Finset.range K, f m ≤ ∫ x : ℝ in (1 : ℝ)..(K : ℝ), f x := by
    have h1K : 1 ≤ K := by omega
    have hrange_eq : ∑ m ∈ Finset.range K, f m = ∑ m ∈ Finset.Ico 1 K, f m := by
      have hcon := Finset.sum_Ico_consecutive (fun m : ℕ ↦ f m) (Nat.zero_le 1) h1K
      rw [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, hf0,
        zero_add, Nat.Ico_zero_eq_range] at hcon
      exact hcon.symm
    rw [hrange_eq]
    have hmonoK : MonotoneOn f (Icc ((1 : ℕ) : ℝ) (K : ℝ)) := by
      simpa only [Nat.cast_one] using hmono.mono (Icc_subset_Icc_right hK_le_b)
    simpa only [Nat.cast_one] using MonotoneOn.sum_le_integral_Ico h1K hmonoK
  have hsum_right :
      (∑' n : ℕ, f (n + (K + 1) + 1 : ℕ)) ≤ ∫ x : ℝ in Ioi (K : ℝ), f x := by
    have hanti_Kp1 : AntitoneOn f (Ici ((K + 1 : ℕ) : ℝ)) :=
      hanti.mono (Ici_subset_Ici.mpr hb_lt_Kp1.le)
    have h1_Kp1 : 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have h1_K : 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have htsum_le := AntitoneOn.tsum_comp_add_le_integral (K + 1) hanti_Kp1
      (integrableOn_mul_log_exp_Ioi hη_pos h1_Kp1) fun t ht ↦ by
        have ht1 : 1 < t := lt_of_le_of_lt h1_Kp1 ht
        exact mul_nonneg (mul_nonneg (zero_lt_one.trans ht1).le (Real.log_nonneg ht1.le))
          (Real.exp_pos _).le
    refine htsum_le.trans (setIntegral_mono_set (integrableOn_mul_log_exp_Ioi hη_pos h1_K) ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := lt_of_le_of_lt h1_K ht
      exact mul_nonneg (mul_nonneg (zero_lt_one.trans ht1).le (Real.log_nonneg ht1.le))
        (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun t ht ↦
        lt_of_le_of_lt (by exact_mod_cast Nat.le_succ K) ht
  have hint_full := integrableOn_mul_log_exp_Ioi hη_pos le_rfl
  have h1_K : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hint_combine :
      (∫ x : ℝ in (1 : ℝ)..(K : ℝ), f x) + (∫ x : ℝ in Ioi (K : ℝ), f x) =
        ∫ x : ℝ in Ioi (1 : ℝ), f x := by
    rw [intervalIntegral.integral_of_le h1_K,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi h1_K)),
      Ioc_union_Ioi_eq_Ioi h1_K]
  have hfK : f K ≤ 1 / (η * Real.exp 1) := hmax K h1_K
  have hfKp1 : f (K + 1 : ℕ) ≤ 1 / (η * Real.exp 1) :=
    hmax (K + 1 : ℕ) (by exact_mod_cast (by omega : 1 ≤ K + 1))
  have h2max_le : 2 * (1 / (η * Real.exp 1)) ≤ ξ / (η ^ 2 * Real.log (1 / η)) := by
    rw [mul_one_div, div_le_div_iff₀ (mul_pos hη_pos (Real.exp_pos 1))
      (mul_pos (sq_pos_of_pos hη_pos) hlog_pos)]
    have herr_le : η * Real.log (1 / η) ≤ ξ * Real.exp 1 / 2 := herr
    nlinarith
  rw [htsum_split]
  calc (∑ m ∈ Finset.range K, f m) + f K + f (K + 1 : ℕ) +
          ∑' n : ℕ, f (n + (K + 1) + 1 : ℕ)
      ≤ ((∫ x : ℝ in (1 : ℝ)..(K : ℝ), f x) + ∫ x : ℝ in Ioi (K : ℝ), f x) +
          2 * (1 / (η * Real.exp 1)) := by linarith
    _ = (∫ x : ℝ in Ioi (1 : ℝ), f x) + 2 * (1 / (η * Real.exp 1)) := by rw [hint_combine]
    _ ≤ (∫ x : ℝ in Ioi (1 : ℝ), f x) + ξ / (η ^ 2 * Real.log (1 / η)) :=
        add_le_add le_rfl h2max_le

/-- **Sum-to-integral lower bound**: for every $\xi > 0$, eventually as $\eta \to 0^+$,
$\int_1^\infty x \log x \, e^{-\eta x \log x} \, dx - \frac{\xi}{\eta^2 \log(1 / \eta)} \le
\sum_{m=0}^\infty m \log m \, e^{-\eta m \log m}$. -/
theorem eventually_integral_sub_le_tsum_mul_log_exp {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      (∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x)) -
          ξ / (η ^ 2 * Real.log (1 / η)) ≤
        ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m) := by
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * Real.log 2)),
    tendsto_log_inv_atTop.eventually_gt_atTop 1,
    tendsto_mul_log_inv_nhdsGT_zero.eventually (Iic_mem_nhds (mul_pos hξ (Real.exp_pos 1)))]
    with η hη hη_small hlog_gt1 herr
  have hη_pos : 0 < η := hη
  have hlog_pos : 0 < Real.log (1 / η) := zero_lt_one.trans hlog_gt1
  obtain ⟨b, hb1, hb_eq⟩ := exists_mul_log_eq_inv hη_pos
  obtain ⟨hmono, hanti, hmax, hsum⟩ := mul_log_exp_monotone_antitone_bounds hη_pos hb1 hb_eq
  let f : ℝ → ℝ := fun x ↦ x * Real.log x * Real.exp (-η * x * Real.log x)
  have hb_gt2 : 2 < b := by
    by_contra! hb_le2
    have hub : b * Real.log b ≤ 2 * Real.log 2 :=
      mul_le_mul hb_le2 (Real.log_le_log (zero_lt_one.trans hb1) hb_le2)
        (Real.log_nonneg hb1.le) two_pos.le
    rw [hb_eq] at hub
    have hlt := hη_small.2
    have hgt : 2 * Real.log 2 < 1 / η :=
      (lt_div_iff₀ hη_pos).mpr
        ((lt_div_iff₀' (mul_pos two_pos (Real.log_pos one_lt_two))).mp hlt)
    linarith
  let K : ℕ := ⌊b⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor hb_gt2.le
  have hK_le_b : (K : ℝ) ≤ b := Nat.floor_le (zero_lt_one.trans hb1).le
  have hb_lt_Kp1 : b < ((K + 1 : ℕ) : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one b
  have h1_K : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have h1_Kp1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  have hint_left : ∫ x : ℝ in Ioc (1 : ℝ) (K : ℝ), f x ≤ ∑ m ∈ Finset.range (K + 1), f m := by
    rw [← intervalIntegral.integral_of_le h1_K]
    have hmonoK : MonotoneOn f (Icc ((1 : ℕ) : ℝ) (K : ℝ)) := by
      simpa only [Nat.cast_one] using hmono.mono (Icc_subset_Icc_right hK_le_b)
    have hle : ∫ x : ℝ in (1 : ℝ)..(K : ℝ), f x ≤ ∑ i ∈ Finset.Ico 1 K, f ((i + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_one] using MonotoneOn.integral_le_sum_Ico (by omega : 1 ≤ K) hmonoK
    have hsum_eq :
        (∑ i ∈ Finset.Ico 1 K, f ((i + 1 : ℕ) : ℝ)) = ∑ m ∈ Finset.range (K + 1), f m := by
      rw [Finset.sum_Ico_eq_sum_range]
      have h1 : ∑ x ∈ Finset.range (K - 1), f ((1 + x + 1 : ℕ) : ℝ) =
          ∑ x ∈ Finset.range (K - 1), f ((x + 2 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [show 1 + x + 1 = x + 2 by omega]
      rw [h1]
      have h2 := Finset.sum_range_add (fun m : ℕ ↦ f m) 2 (K - 1)
      have h2K : 2 + (K - 1) = K + 1 := by omega
      have h2sum : (∑ x ∈ Finset.range 2, f (x : ℕ)) = f (0 : ℕ) + f (1 : ℕ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [h2K, h2sum, Nat.cast_zero, Nat.cast_one, hf0, hf1, add_zero, zero_add] at h2
      have h3 : (∑ x ∈ Finset.range (K - 1), f ((2 + x : ℕ) : ℝ)) =
          ∑ x ∈ Finset.range (K - 1), f ((x + 2 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [show 2 + x = x + 2 by omega]
      linarith
    exact hle.trans_eq hsum_eq
  have hint_full := integrableOn_mul_log_exp_Ioi hη_pos le_rfl
  have hint_mid : ∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x ≤ 1 / (η * Real.exp 1) := by
    have hK_le_Kp1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
    have hle_const : ∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x ≤
        ∫ _x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), 1 / (η * Real.exp 1) := by
      refine setIntegral_mono_on
        (hint_full.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h1_K)))
        (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ ?_
      exact hmax x (h1_K.trans hx.1.le)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hK_le_Kp1, smul_eq_mul] at hle_const
    have hlen : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
    rwa [hlen, one_mul] at hle_const
  have hint_right :
      ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x ≤ ∑' n : ℕ, f (n + (K + 1) : ℕ) := by
    have hanti_Kp1 : AntitoneOn f (Ici ((K + 1 : ℕ) : ℝ)) :=
      hanti.mono (Ici_subset_Ici.mpr hb_lt_Kp1.le)
    exact AntitoneOn.integral_le_tsum_comp_add (K + 1) hanti_Kp1 hsum fun t ht ↦ by
      have ht1 : 1 < t := lt_of_le_of_lt h1_Kp1 ht
      exact mul_nonneg (mul_nonneg (zero_lt_one.trans ht1).le (Real.log_nonneg ht1.le))
        (Real.exp_pos _).le
  have hK_le_Kp1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  have hint_split :
      ∫ x : ℝ in Ioi (1 : ℝ), f x =
        (∫ x : ℝ in Ioc (1 : ℝ) (K : ℝ), f x) +
          (∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x) +
          ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x := by
    have u1 : ∫ x : ℝ in Ioi (1 : ℝ), f x =
        (∫ x : ℝ in Ioc (1 : ℝ) (K : ℝ), f x) + ∫ x : ℝ in Ioi (K : ℝ), f x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi h1_K)),
        Ioc_union_Ioi_eq_Ioi h1_K]
    have u2 : ∫ x : ℝ in Ioi (K : ℝ), f x =
        (∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x) +
          ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h1_K)))
        (hint_full.mono_set (Ioi_subset_Ioi h1_Kp1)),
        Ioc_union_Ioi_eq_Ioi hK_le_Kp1]
    rw [u1, u2, add_assoc]
  have htsum_eq :
      (∑ m ∈ Finset.range (K + 1), f m) + (∑' n : ℕ, f (n + (K + 1) : ℕ)) = ∑' m : ℕ, f m :=
    hsum.sum_add_tsum_nat_add (K + 1)
  have herr_bound : 1 / (η * Real.exp 1) ≤ ξ / (η ^ 2 * Real.log (1 / η)) := by
    rw [div_le_div_iff₀ (mul_pos hη_pos (Real.exp_pos 1))
      (mul_pos (sq_pos_of_pos hη_pos) hlog_pos)]
    have herr_le : η * Real.log (1 / η) ≤ ξ * Real.exp 1 := herr
    nlinarith
  have hsum_all :
      ∫ x : ℝ in Ioi (1 : ℝ), f x ≤ (∑' m : ℕ, f m) + ξ / (η ^ 2 * Real.log (1 / η)) := by
    calc ∫ x : ℝ in Ioi (1 : ℝ), f x
        = (∫ x : ℝ in Ioc (1 : ℝ) (K : ℝ), f x) +
            (∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x) +
            ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x := hint_split
      _ ≤ (∑ m ∈ Finset.range (K + 1), f m) + 1 / (η * Real.exp 1) +
            ∑' n : ℕ, f (n + (K + 1) : ℕ) := add_le_add (add_le_add hint_left hint_mid) hint_right
      _ = ((∑ m ∈ Finset.range (K + 1), f m) + ∑' n : ℕ, f (n + (K + 1) : ℕ)) +
            1 / (η * Real.exp 1) := by ring
      _ = (∑' m : ℕ, f m) + 1 / (η * Real.exp 1) := by rw [htsum_eq]
      _ ≤ (∑' m : ℕ, f m) + ξ / (η ^ 2 * Real.log (1 / η)) := add_le_add le_rfl herr_bound
  exact sub_le_iff_le_add.mpr hsum_all

/-! ### Prime Exponential Sum Asymptotic -/

/-- Asymptotic of the integral comparison series $\sum m \log m \, e^{-\eta m \log m}$ as
$\eta \to 0^+$. -/
theorem tsum_mul_log_exp_isEquivalent :
    (fun η : ℝ ↦ ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) ~[𝓝[>] 0]
      fun η : ℝ ↦ 1 / (η ^ 2 * Real.log (1 / η)) := by
  have hne : ∀ᶠ η : ℝ in 𝓝[>] 0, 1 / (η ^ 2 * Real.log (1 / η)) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0]
      with η hη hlog
    exact (div_pos one_pos (mul_pos (sq_pos_of_pos hη) hlog)).ne'
  rw [isEquivalent_iff_tendsto_one hne, Metric.tendsto_nhds]
  intro ε hε
  let ξ : ℝ := min (ε / 4) (1 / 2)
  have hξ_pos : 0 < ξ := lt_min (by linarith) (by norm_num)
  have hξ_le : 2 * ξ < ε := by
    have := min_le_left (ε / 4) (1 / 2)
    linarith
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_inv_atTop.eventually_gt_atTop 0,
    eventually_integral_mul_log_exp_le hξ_pos,
    eventually_le_integral_mul_log_exp hξ_pos,
    eventually_tsum_mul_log_exp_le_integral_add hξ_pos,
    eventually_integral_sub_le_tsum_mul_log_exp hξ_pos]
    with η hη hlog hint_hi hint_lo hsum_hi hsum_lo
  have hden_pos : 0 < 1 / (η ^ 2 * Real.log (1 / η)) :=
    div_pos one_pos (mul_pos (sq_pos_of_pos hη) hlog)
  have hhi : (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) ≤
      (1 + 2 * ξ) * (1 / (η ^ 2 * Real.log (1 / η))) := by
    calc (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m))
        ≤ (1 + ξ) / (η ^ 2 * Real.log (1 / η)) + ξ / (η ^ 2 * Real.log (1 / η)) :=
          hsum_hi.trans (add_le_add hint_hi le_rfl)
      _ = (1 + 2 * ξ) * (1 / (η ^ 2 * Real.log (1 / η))) := by ring
  have hlo : (1 - 2 * ξ) * (1 / (η ^ 2 * Real.log (1 / η))) ≤
      ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m) := by
    calc (1 - 2 * ξ) * (1 / (η ^ 2 * Real.log (1 / η)))
        = (1 - ξ) / (η ^ 2 * Real.log (1 / η)) - ξ / (η ^ 2 * Real.log (1 / η)) := by ring
      _ ≤ ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m) :=
          (sub_le_sub_right hint_lo _).trans hsum_lo
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  have hdiv_hi :
      (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) /
        (1 / (η ^ 2 * Real.log (1 / η))) ≤ 1 + 2 * ξ :=
    (div_le_iff₀ hden_pos).mpr hhi
  have hdiv_lo :
      1 - 2 * ξ ≤
        (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-η * m * Real.log m)) /
          (1 / (η ^ 2 * Real.log (1 / η))) :=
    (le_div_iff₀ hden_pos).mpr hlo
  constructor <;> linarith


end Papers.arxiv_2606_06068
