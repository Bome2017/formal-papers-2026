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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_06068.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Exponential Sums for Power Partitions

This module establishes the unimodal sum-to-integral upper and lower estimates for
$\sum_{m=0}^\infty m^q e^{-\delta m^p}$ and specifically for
$\sum_{m=0}^\infty m^d e^{-\delta m^d}$, together with power-series
zeta and constant identities needed for Sections 3–4 of Asaf Cohen Antonir and Asaf Shapira,
*An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`).

## Main declarations

- `Papers.arxiv_2606_06068.tsum_rpow_mul_exp_neg_mul_rpow_le`: general unimodal sum-to-integral
  upper bound for $\sum_{m=0}^\infty m^q e^{-\delta m^p}$ ($p, q, \delta > 0$).
- `Papers.arxiv_2606_06068.le_tsum_rpow_mul_exp_neg_mul_rpow`: general unimodal sum-to-integral
  lower bound for $\sum_{m=0}^\infty m^q e^{-\delta m^p}$ ($p, q, \delta > 0$).
- `Papers.arxiv_2606_06068.tsum_power_exp_le`,
  `Papers.arxiv_2606_06068.exists_tsum_power_exp_le`,
  `Papers.arxiv_2606_06068.exists_le_tsum_power_exp`: estimates for
  $\sum_{m=0}^\infty m^d e^{-\delta m^d}$.
- `Papers.arxiv_2606_06068.zeta_one_add_inv_pos`,
  `Papers.arxiv_2606_06068.sum_Icc_inv_rpow_le_zeta`,
  `Papers.arxiv_2606_06068.powerPartitionConst_pow`.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 3 (`\label{eq:floors_powers}`, lines 300–310):
  `Papers.arxiv_2606_06068.tsum_rpow_mul_exp_neg_mul_rpow_le`,
  `Papers.arxiv_2606_06068.tsum_power_exp_le`,
  `Papers.arxiv_2606_06068.exists_tsum_power_exp_le`,
  `Papers.arxiv_2606_06068.exists_le_tsum_power_exp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_06068

private lemma rpow_mul_exp_neg_rpow_unimodal {p q δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    let a : ℝ := (q / (δ * p)) ^ (1 / p)
    0 < a ∧
      MonotoneOn (fun x : ℝ ↦ x ^ q * Real.exp (-δ * x ^ p)) (Icc 0 a) ∧
      AntitoneOn (fun x : ℝ ↦ x ^ q * Real.exp (-δ * x ^ p)) (Ici a) ∧
      (∀ x : ℝ, 0 ≤ x →
        x ^ q * Real.exp (-δ * x ^ p) ≤ (q / (δ * p * Real.exp 1)) ^ (q / p)) ∧
      IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp (-δ * x ^ p)) (Ioi 0) ∧
      Summable (fun m : ℕ ↦ (m : ℝ) ^ q * Real.exp (-δ * (m : ℝ) ^ p)) := by
  let a : ℝ := (q / (δ * p)) ^ (1 / p)
  let f : ℝ → ℝ := fun x ↦ x ^ q * Real.exp (-δ * x ^ p)
  let f' : ℝ → ℝ := fun x ↦ x ^ (q - 1) * (q - δ * p * x ^ p) * Real.exp (-δ * x ^ p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hap : a ^ p = q / (δ * p) := by
    dsimp only [a]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine (Real.continuous_rpow_const hq.le).continuousOn.mul ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_rpow_const hp.le))).continuousOn
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have hxq : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x := by
      simpa using (hasDerivAt_id' x).rpow_const (p := q) (Or.inl hx.ne')
    have hxp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := by
      simpa using (hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.ne')
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-δ * t ^ p))
        (Real.exp (-δ * x ^ p) * (-δ * (p * x ^ (p - 1)))) x :=
      (hxp.const_mul (-δ)).exp
    convert hxq.mul hexp using 1
    dsimp only [f']
    have hpow : x ^ (q - 1) * x ^ p = x ^ (q - 1 + p) := (Real.rpow_add hx _ _).symm
    have hpow2 : x ^ q * x ^ (p - 1) = x ^ (q - 1 + p) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    symm
    calc q * x ^ (q - 1) * Real.exp (-δ * x ^ p) +
            x ^ q * (Real.exp (-δ * x ^ p) * (-δ * (p * x ^ (p - 1))))
        = q * x ^ (q - 1) * Real.exp (-δ * x ^ p) -
            δ * p * (x ^ q * x ^ (p - 1)) * Real.exp (-δ * x ^ p) := by ring
      _ = (q * x ^ (q - 1) - δ * p * (x ^ (q - 1) * x ^ p)) * Real.exp (-δ * x ^ p) := by
          rw [hpow2, hpow]
          ring
      _ = x ^ (q - 1) * (q - δ * p * x ^ p) * Real.exp (-δ * x ^ p) := by ring
  have hmono : MonotoneOn f (Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 a)
      (hf_cont.mono Icc_subset_Ici_self) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx_mem : x ∈ Ioo 0 a := (interior_Icc (a := (0 : ℝ)) (b := a)) ▸ hx
      exact (hf_deriv x hx_mem.1).hasDerivWithinAt
    · have hx_mem : x ∈ Ioo 0 a := (interior_Icc (a := (0 : ℝ)) (b := a)) ▸ hx
      have hxp_le : x ^ p ≤ q / (δ * p) := by
        rw [← hap]
        exact Real.rpow_le_rpow hx_mem.1.le hx_mem.2.le hp.le
      have hdiff : 0 ≤ q - δ * p * x ^ p := by
        have := (le_div_iff₀' (mul_pos hδ hp)).mp hxp_le
        linarith
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_mem.1.le _) hdiff) (Real.exp_pos _).le
  have hanti : AntitoneOn f (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici a)
      (hf_cont.mono (Ici_subset_Ici.mpr ha_pos.le)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hf_deriv x (ha_pos.trans hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have hx_mem : a < x := hx
      have hxp_ge : q / (δ * p) ≤ x ^ p := by
        rw [← hap]
        exact Real.rpow_le_rpow ha_pos.le hx_mem.le hp.le
      have hdiff : q - δ * p * x ^ p ≤ 0 := by
        have := (div_le_iff₀' (mul_pos hδ hp)).mp hxp_ge
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ha_pos.trans hx_mem).le _) hdiff)
        (Real.exp_pos _).le
  have hmax_val : f a = (q / (δ * p * Real.exp 1)) ^ (q / p) := by
    dsimp only [f]
    have h1 : Real.exp (-δ * a ^ p) = Real.exp (-(q / p)) := by
      rw [hap]
      congr 1
      field_simp [hδ.ne', hp.ne']
    have h2 : (Real.exp 1) ^ (-(q / p)) = Real.exp (-(q / p)) := by
      rw [Real.exp_one_rpow]
    have h3 : a ^ q = (q / (δ * p)) ^ (q / p) := by
      dsimp only [a]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [h1, h3, ← h2, Real.rpow_neg (Real.exp_pos 1).le, ← Real.inv_rpow (Real.exp_pos 1).le,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have hmax : ∀ x : ℝ, 0 ≤ x → f x ≤ (q / (δ * p * Real.exp 1)) ^ (q / p) := by
    intro x hx
    rw [← hmax_val]
    rcases le_total x a with hxa | hax
    · exact hmono ⟨hx, hxa⟩ ⟨ha_pos.le, le_rfl⟩ hxa
    · exact hanti le_rfl hax hax
  have hint_pos : IntegrableOn f (Ioi 0) := by
    have hlo : (fun x : ℝ ↦ x ^ (q + 2)) =o[atTop] fun x : ℝ ↦ Real.exp (δ * x ^ p) := by
      have hbase := (isLittleO_rpow_exp_pos_mul_atTop ((q + 2) / p) hδ).comp_tendsto
        (tendsto_rpow_atTop hp)
      refine hbase.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with x hx
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hp.ne']
    have hbigO : f =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop 0, hlo.bound one_pos] with x hx hb
      have hxp_pos : 0 < Real.exp (δ * x ^ p) := Real.exp_pos _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.norm_of_nonneg hxp_pos.le, one_mul] at hb
      have hfx_nn : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hfx_nn, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), one_mul]
      have hinv : Real.exp (-δ * x ^ p) ≤ x ^ (-(q + 2)) := by
        rw [neg_mul, Real.exp_neg, Real.rpow_neg hx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx _) hb
      calc f x = x ^ q * Real.exp (-δ * x ^ p) := rfl
        _ ≤ x ^ q * x ^ (-(q + 2)) := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx.le _)
        _ = x ^ (-2 : ℝ) := by rw [← Real.rpow_add hx]; congr 1; ring
    obtain ⟨C, _, hC_with⟩ := hbigO.exists_nonneg
    obtain ⟨B, hCB⟩ := eventually_atTop.mp hC_with.bound
    let B' : ℝ := max 1 B
    have hB1 : 1 ≤ B' := le_max_left _ _
    have hint1 : IntegrableOn f (Ioc 0 B') :=
      (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn f (Ioi B') := by
      have hB0 : 0 < B' := by linarith
      have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (-2 : ℝ)) (Ioi B') :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hB0).const_mul C
      have hcont_B' : ContinuousOn f (Ioi B') :=
        hf_cont.mono (Ioi_subset_Ici hB0.le)
      refine hdom.mono' (hcont_B'.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxB : B ≤ x := (le_max_right _ _).trans hx.le
      have hx_pos : 0 < x := hB0.trans hx
      have hbx := hCB x hxB
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hbx
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ B')]
    exact hint1.union hint2
  refine ⟨ha_pos, hmono, hanti, hmax, hint_pos, ?_⟩
  let N : ℕ := ⌈a⌉₊ + 1
  have haN : a ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil a]
  refine AntitoneOn.summable_of_integrableOn_Ioi (N := N) (hanti.mono (Ici_subset_Ici.mpr haN))
    (hint_pos.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg N))) fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ((Nat.cast_nonneg N).trans ht.le) _) (Real.exp_pos _).le

/-- **General unimodal sum-to-integral upper bound**: for all $p, q, \delta > 0$,
$\sum_{m=0}^\infty m^q e^{-\delta m^p} \le
\delta^{-(q + 1) / p} \frac{1}{p} \Gamma\!\left(\frac{q + 1}{p}\right) +
2 \left(\frac{q}{\delta p e}\right)^{q / p}$. -/
theorem tsum_rpow_mul_exp_neg_mul_rpow_le {p q δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    ∑' m : ℕ, (m : ℝ) ^ q * Real.exp (-δ * (m : ℝ) ^ p) ≤
      δ ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) +
        2 * (q / (δ * p * Real.exp 1)) ^ (q / p) := by
  let a : ℝ := (q / (δ * p)) ^ (1 / p)
  obtain ⟨_, hmono, hanti, hmax, hint, hsum⟩ := rpow_mul_exp_neg_rpow_unimodal hp hq hδ
  let f : ℝ → ℝ := fun x ↦ x ^ q * Real.exp (-δ * x ^ p)
  let K : ℕ := Nat.floor a
  have hK_le : (K : ℝ) ≤ a := Nat.floor_le (Real.rpow_pos_of_pos (by positivity) _).le
  have ha_lt_Kp1 : a < ((K + 1 : ℕ) : ℝ) := by simpa [K] using Nat.lt_floor_add_one a
  have htsum_split : (∑' m : ℕ, f m) =
      (∑ m ∈ Finset.range K, f m) + f K + f (K + 1 : ℕ) +
        ∑' n : ℕ, f (n + (K + 1) + 1 : ℕ) := by
    have h1 := (hsum.sum_add_tsum_nat_add (K + 2)).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
    have hshift : (∑' i : ℕ, f (i + (K + 2) : ℕ)) = ∑' n : ℕ, f (n + (K + 1) + 1 : ℕ) :=
      tsum_congr fun n ↦ by rw [show n + (K + 2) = n + (K + 1) + 1 by omega]
    linarith
  have hsum_left : ∑ m ∈ Finset.range K, f m ≤ ∫ x : ℝ in (0 : ℝ)..(K : ℝ), f x := by
    rw [← Nat.Ico_zero_eq_range]
    have hmonoK : MonotoneOn f (Icc ((0 : ℕ) : ℝ) (K : ℝ)) := by
      simpa only [Nat.cast_zero] using hmono.mono (Icc_subset_Icc_right hK_le)
    simpa only [Nat.cast_zero] using MonotoneOn.sum_le_integral_Ico (Nat.zero_le K) hmonoK
  have hsum_right :
      (∑' n : ℕ, f (n + (K + 1) + 1 : ℕ)) ≤ ∫ x : ℝ in Ioi (K : ℝ), f x := by
    have hanti_Kp1 : AntitoneOn f (Ici ((K + 1 : ℕ) : ℝ)) :=
      hanti.mono (Ici_subset_Ici.mpr ha_lt_Kp1.le)
    have htsum_le := AntitoneOn.tsum_comp_add_le_integral (K + 1) hanti_Kp1
      (hint.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg _))) fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ((Nat.cast_nonneg _).trans ht.le) _) (Real.exp_pos _).le
    refine htsum_le.trans (setIntegral_mono_set
      (hint.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg _))) ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ((Nat.cast_nonneg _).trans ht.le) _) (Real.exp_pos _).le
    · exact Eventually.of_forall fun t ht ↦ lt_of_le_of_lt (by exact_mod_cast Nat.le_succ K) ht
  have hint_combine : (∫ x : ℝ in (0 : ℝ)..(K : ℝ), f x) + (∫ x : ℝ in Ioi (K : ℝ), f x) =
      ∫ x : ℝ in Ioi (0 : ℝ), f x := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg K),
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg K))),
      Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg K)]
  have hfK := hmax K (Nat.cast_nonneg K)
  have hfKp1 := hmax (K + 1 : ℕ) (Nat.cast_nonneg _)
  have hint_eq : ∫ x : ℝ in Ioi (0 : ℝ), f x =
      δ ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) :=
    integral_rpow_mul_exp_neg_mul_rpow hp (by linarith : (-1 : ℝ) < q) hδ
  rw [htsum_split]
  linarith [hint_combine, hint_eq]

/-- **Unimodal sum-to-integral lower bound**: for all $p, q, \delta > 0$,
$\delta^{-(q + 1) / p} \frac{1}{p} \Gamma\!\left(\frac{q + 1}{p}\right) -
\left(\frac{q}{\delta p e}\right)^{q / p} \le \sum_{m=0}^\infty m^q e^{-\delta m^p}$. -/
theorem le_tsum_rpow_mul_exp_neg_mul_rpow {p q δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    δ ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) -
        (q / (δ * p * Real.exp 1)) ^ (q / p) ≤
      ∑' m : ℕ, (m : ℝ) ^ q * Real.exp (-δ * (m : ℝ) ^ p) := by
  let a : ℝ := (q / (δ * p)) ^ (1 / p)
  obtain ⟨_, hmono, hanti, hmax, hint, hsum⟩ := rpow_mul_exp_neg_rpow_unimodal hp hq hδ
  let f : ℝ → ℝ := fun x ↦ x ^ q * Real.exp (-δ * x ^ p)
  let K : ℕ := Nat.floor a
  have hK_le : (K : ℝ) ≤ a := Nat.floor_le (Real.rpow_pos_of_pos (by positivity) _).le
  have ha_lt_Kp1 : a < ((K + 1 : ℕ) : ℝ) := by simpa [K] using Nat.lt_floor_add_one a
  have hint_left : ∫ x : ℝ in Ioc (0 : ℝ) (K : ℝ), f x ≤ ∑ m ∈ Finset.range (K + 1), f m := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg K)]
    have hmonoK : MonotoneOn f (Icc ((0 : ℕ) : ℝ) (K : ℝ)) := by
      simpa only [Nat.cast_zero] using hmono.mono (Icc_subset_Icc_right hK_le)
    have hle : ∫ x : ℝ in (0 : ℝ)..(K : ℝ), f x ≤
        ∑ i ∈ Finset.Ico 0 K, f ((i + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_zero] using MonotoneOn.integral_le_sum_Ico (Nat.zero_le K) hmonoK
    have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hq.ne']
    have hsum_eq : ∑ i ∈ Finset.Ico 0 K, f ((i + 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.range (K + 1), f m := by
      rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ' (fun m ↦ f (m : ℕ)) K, Nat.cast_zero, hf0,
        add_zero]
    exact hle.trans_eq hsum_eq
  have hint_mid : ∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x ≤
      (q / (δ * p * Real.exp 1)) ^ (q / p) := by
    have hK_Kp1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
    have hle_c : ∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x ≤
        ∫ _x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), (q / (δ * p * Real.exp 1)) ^ (q / p) := by
      refine setIntegral_mono_on
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg K))))
        (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ ?_
      exact hmax x ((Nat.cast_nonneg K).trans hx.1.le)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hK_Kp1, smul_eq_mul] at hle_c
    have hlen : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
    rwa [hlen, one_mul] at hle_c
  have hint_right : ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x ≤
      ∑' n : ℕ, f (n + (K + 1) : ℕ) := by
    have hanti_Kp1 : AntitoneOn f (Ici ((K + 1 : ℕ) : ℝ)) :=
      hanti.mono (Ici_subset_Ici.mpr ha_lt_Kp1.le)
    exact AntitoneOn.integral_le_tsum_comp_add (K + 1) hanti_Kp1 hsum fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ((Nat.cast_nonneg _).trans ht.le) _) (Real.exp_pos _).le
  have hint_split : ∫ x : ℝ in Ioi (0 : ℝ), f x =
      (∫ x : ℝ in Ioc (0 : ℝ) (K : ℝ), f x) +
        (∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x) +
        ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x := by
    have h0K : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hK_Kp1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
    have u1 : ∫ x : ℝ in Ioi (0 : ℝ), f x =
        (∫ x : ℝ in Ioc (0 : ℝ) (K : ℝ), f x) + ∫ x : ℝ in Ioi (K : ℝ), f x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h0K)),
        Ioc_union_Ioi_eq_Ioi h0K]
    have u2 : ∫ x : ℝ in Ioi (K : ℝ), f x =
        (∫ x : ℝ in Ioc (K : ℝ) ((K + 1 : ℕ) : ℝ), f x) +
          ∫ x : ℝ in Ioi ((K + 1 : ℕ) : ℝ), f x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h0K)))
        (hint.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg _))),
        Ioc_union_Ioi_eq_Ioi hK_Kp1]
    rw [u1, u2, add_assoc]
  have hint_eq : ∫ x : ℝ in Ioi (0 : ℝ), f x =
      δ ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) :=
    integral_rpow_mul_exp_neg_mul_rpow hp (by linarith : (-1 : ℝ) < q) hδ
  have htsum_eq := hsum.sum_add_tsum_nat_add (K + 1)
  linarith [hint_left, hint_mid, hint_right, hint_split, hint_eq, htsum_eq]

/-- Power exponential sum upper bound: for every $d > 0$ and $\delta > 0$,
$\sum_{m=0}^\infty m^d e^{-\delta m^d} \le
\frac{\Gamma(1 + 1/d)}{d\,\delta^{1 + 1/d}} + \frac{2}{e\,\delta}$. -/
theorem tsum_power_exp_le {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) ≤
      Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) + 2 / (Real.exp 1 * δ) := by
  have h := tsum_rpow_mul_exp_neg_mul_rpow_le hd hd hδ
  have hpow1 : δ ^ (-(d + 1) / d) * (1 / d) * Real.Gamma ((d + 1) / d) =
      Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by
    have h1 : (d + 1) / d = 1 + 1 / d := by field_simp [hd.ne']
    have h2 : -(d + 1) / d = -(1 + 1 / d) := by field_simp [hd.ne']
    rw [h1, h2, Real.rpow_neg hδ.le]
    ring
  have hpow2 : 2 * (d / (δ * d * Real.exp 1)) ^ (d / d) = 2 / (Real.exp 1 * δ) := by
    rw [div_self hd.ne', Real.rpow_one]
    field_simp [hd.ne', hδ.ne', (Real.exp_pos 1).ne']
  rw [hpow1, hpow2] at h
  exact h

/-- Explicit $\varepsilon$-$\delta_0$ upper bound for $\sum_{m=0}^\infty m^d e^{-\delta m^d}$. -/
theorem exists_tsum_power_exp_le {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) ≤
        (1 + ε) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by
  have hΓ_pos : 0 < Real.Gamma (1 + 1 / d) := Real.Gamma_pos_of_pos (by positivity)
  have h_tend : Tendsto (fun δ : ℝ ↦ (2 * d / Real.exp 1) * δ ^ (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (1 / d)) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / d)).continuousWithinAt
        (x := 0) (s := Ioi 0)
      simpa only [Real.zero_rpow (one_div_pos.mpr hd).ne'] using hcont.tendsto
    simpa only [mul_zero] using h0.const_mul (2 * d / Real.exp 1)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    (h_tend.eventually (Iic_mem_nhds (mul_pos hε hΓ_pos)))
  refine ⟨r, hr_pos, fun δ hδ0 hδr ↦ ?_⟩
  have hmem : δ ∈ Metric.ball 0 r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδr, hδ0⟩
  have hsm := mem_Iic.mp (hr hmem)
  have h2_le : 2 / (Real.exp 1 * δ) ≤ ε * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by
    have hrpow : δ ^ (1 + 1 / d) = δ * δ ^ (1 / d) := by
      rw [Real.rpow_add hδ0, Real.rpow_one]
    rw [hrpow, div_le_div_iff₀ (mul_pos (Real.exp_pos 1) hδ0)
      (mul_pos hd (mul_pos hδ0 (Real.rpow_pos_of_pos hδ0 _)))]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc 2 * (d * (δ * δ ^ (1 / d)))
        = Real.exp 1 * δ * ((2 * d / Real.exp 1) * δ ^ (1 / d)) := by
          field_simp
      _ ≤ Real.exp 1 * δ * (ε * Real.Gamma (1 + 1 / d)) :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ε * Real.Gamma (1 + 1 / d) * (Real.exp 1 * δ) := by ring
  have hbase := tsum_power_exp_le hd hδ0
  calc ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d)
      ≤ Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) + 2 / (Real.exp 1 * δ) := hbase
    _ ≤ Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) +
          ε * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by linarith
    _ = (1 + ε) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by ring

/-- Explicit $\varepsilon$-$\delta_0$ lower bound for $\sum_{m=0}^\infty m^d e^{-\delta m^d}$. -/
theorem exists_le_tsum_power_exp {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (1 - ε) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) ≤
        ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) := by
  have hΓ_pos : 0 < Real.Gamma (1 + 1 / d) := Real.Gamma_pos_of_pos (by positivity)
  have h_tend : Tendsto (fun δ : ℝ ↦ (d / Real.exp 1) * δ ^ (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (1 / d)) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / d)).continuousWithinAt
        (x := 0) (s := Ioi 0)
      simpa only [Real.zero_rpow (one_div_pos.mpr hd).ne'] using hcont.tendsto
    simpa only [mul_zero] using h0.const_mul (d / Real.exp 1)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    (h_tend.eventually (Iic_mem_nhds (mul_pos hε hΓ_pos)))
  refine ⟨r, hr_pos, fun δ hδ0 hδr ↦ ?_⟩
  have hmem : δ ∈ Metric.ball 0 r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδr, hδ0⟩
  have hsm := mem_Iic.mp (hr hmem)
  have h1_le : 1 / (Real.exp 1 * δ) ≤ ε * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by
    have hrpow : δ ^ (1 + 1 / d) = δ * δ ^ (1 / d) := by
      rw [Real.rpow_add hδ0, Real.rpow_one]
    rw [hrpow, div_le_div_iff₀ (mul_pos (Real.exp_pos 1) hδ0)
      (mul_pos hd (mul_pos hδ0 (Real.rpow_pos_of_pos hδ0 _)))]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc 1 * (d * (δ * δ ^ (1 / d)))
        = Real.exp 1 * δ * ((d / Real.exp 1) * δ ^ (1 / d)) := by
          field_simp
      _ ≤ Real.exp 1 * δ * (ε * Real.Gamma (1 + 1 / d)) :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ε * Real.Gamma (1 + 1 / d) * (Real.exp 1 * δ) := by ring
  have hbase := le_tsum_rpow_mul_exp_neg_mul_rpow hd hd hδ0
  have hpow1 : δ ^ (-(d + 1) / d) * (1 / d) * Real.Gamma ((d + 1) / d) =
      Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by
    have h1 : (d + 1) / d = 1 + 1 / d := by field_simp [hd.ne']
    have h2 : -(d + 1) / d = -(1 + 1 / d) := by field_simp [hd.ne']
    rw [h1, h2, Real.rpow_neg hδ0.le]
    ring
  have hpow2 : (d / (δ * d * Real.exp 1)) ^ (d / d) = 1 / (Real.exp 1 * δ) := by
    rw [div_self hd.ne', Real.rpow_one]
    field_simp [hd.ne', hδ0.ne', (Real.exp_pos 1).ne']
  rw [hpow1, hpow2] at hbase
  calc (1 - ε) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d))
      = Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) -
          ε * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) := by ring
    _ ≤ Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) - 1 / (Real.exp 1 * δ) :=
        sub_le_sub_left h1_le _
    _ ≤ ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) := hbase

/-- Positivity of $\zeta(1 + 1/d)$ for all $d > 0$. -/
theorem zeta_one_add_inv_pos {d : ℝ} (hd : 0 < d) :
    0 < (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
  have hs : 1 < 1 + 1 / d := by linarith [one_div_pos.mpr hd]
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have h1 : 1 ≤ (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
    simpa using le_hasSum hsum 0 fun j _ ↦ by positivity
  linarith

/-- Partial sums $\sum_{k=1}^N k^{-(1+1/d)} \le \zeta(1 + 1/d)$ for $d > 0$. -/
theorem sum_Icc_inv_rpow_le_zeta {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d) ≤
      (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
  have hs : 1 < 1 + 1 / d := by linarith [one_div_pos.mpr hd]
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hsum' : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ (1 + 1 / d))
      (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by
    refine hsum.congr_fun fun j ↦ ?_
    have : (((j : ℝ) + 1) ^ (-(1 + 1 / d))) =
        1 / ((j + 1 : ℕ) : ℝ) ^ (1 + 1 / d) := by
      rw [Real.rpow_neg (by positivity), one_div]
      push_cast
      ring
    exact this.symm
  have hrange := sum_le_hasSum (Finset.range N) (fun j _ ↦ by positivity) hsum'
  have hbij : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d) =
      ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ (1 + 1 / d) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show (k : ℝ) = ((k - 1 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : k = k - 1 + 1)]
  rw [hbij]
  exact hrange

/-- Power identity for `powerPartitionConst d` raised to `1 + 1 / d`. -/
theorem powerPartitionConst_pow {d : ℝ} (hd : 0 < d) :
    powerPartitionConst d ^ (1 + 1 / d) =
      (d + 1) ^ (1 + 1 / d) * ((1 / d) * Real.Gamma (1 + 1 / d) *
        (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) := by
  have hΓ_pos : 0 < Real.Gamma (1 + 1 / d) := Real.Gamma_pos_of_pos (by positivity)
  have hζ_pos : 0 < (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := zeta_one_add_inv_pos hd
  have hbase_nn : 0 ≤ (1 / d) * Real.Gamma (1 + 1 / d) *
      (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := by positivity
  rw [powerPartitionConst_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase_nn _),
    ← Real.rpow_mul hbase_nn]
  have hexp : (d / (d + 1)) * (1 + 1 / d) = 1 := by
    have hd1 : d + 1 ≠ 0 := by linarith
    field_simp [hd.ne', hd1]
  rw [hexp, Real.rpow_one]

end Papers.arxiv_2606_06068
