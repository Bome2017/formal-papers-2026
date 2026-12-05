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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Papers.arxiv_2606_06068.PrimeIntegral
import Papers.arxiv_2606_06068.PrimeLogSum

/-!
# Exponential Prime Sums and Taylor Bounds for the Prime Partition Auxiliary Function

This module formalizes the analytic lemmas from Section 5 of Asaf Cohen Antonir and Asaf Shapira,
*An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`):

* the prime exponential sum asymptotic `Papers.arxiv_2606_06068.primeExpWeightSum_isEquivalent`:
  $\sum_{p \in \mathcal{P}} p e^{-\delta p} \sim \delta^{-2} / \log(1 / \delta)$ as
  $\delta \to 0^+$, together with explicit $\varepsilon$-$\delta_0$ upper and lower bounds;
* first and second derivatives and explicit Taylor upper and lower bounds for the auxiliary
  function $f(x) = \sqrt{x / \log(10 x)}$:
  `Papers.arxiv_2606_06068.primeAuxF_sub_le` and `Papers.arxiv_2606_06068.primeAuxF_sub_ge`.

## Main declarations

- `Papers.arxiv_2606_06068.primeExpWeightSum`,
  `Papers.arxiv_2606_06068.summable_primeExpWeightSum`,
  `Papers.arxiv_2606_06068.primeExpWeightSum_eq_tsum_nth`
- `Papers.arxiv_2606_06068.primeExpWeightSum_isEquivalent`,
  `Papers.arxiv_2606_06068.exists_primeExpWeightSum_le`,
  `Papers.arxiv_2606_06068.exists_le_primeExpWeightSum`
- `Papers.arxiv_2606_06068.primeAuxF`, `Papers.arxiv_2606_06068.primeAuxFDeriv`,
  `Papers.arxiv_2606_06068.primeAuxFSecondDeriv`,
  `Papers.arxiv_2606_06068.primeAuxFDeriv_pos`,
  `Papers.arxiv_2606_06068.primeAuxFSecondDeriv_neg`,
  `Papers.arxiv_2606_06068.primeAuxFSecondDeriv_eq`
- `Papers.arxiv_2606_06068.hasDerivAt_primeAuxF`,
  `Papers.arxiv_2606_06068.hasDerivAt_primeAuxFDeriv`,
  `Papers.arxiv_2606_06068.deriv_primeAuxF`,
  `Papers.arxiv_2606_06068.deriv_deriv_primeAuxF`,
  `Papers.arxiv_2606_06068.primeAuxF_sub_le`,
  `Papers.arxiv_2606_06068.primeAuxF_sub_ge`

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 5, Lemma
  (`\label{lem:prime_sum}`, lines 393–395 & 550–597):
  `Papers.arxiv_2606_06068.primeExpWeightSum_isEquivalent`,
  `Papers.arxiv_2606_06068.exists_primeExpWeightSum_le`,
  `Papers.arxiv_2606_06068.exists_le_primeExpWeightSum`
- `PrimePartitionsFinal.tex`, Section 5, Lemma
  (`\label{lem:Taylor_series}`, lines 446–477) and Section 6 (line 605):
  `Papers.arxiv_2606_06068.primeAuxF`, `Papers.arxiv_2606_06068.primeAuxFDeriv`,
  `Papers.arxiv_2606_06068.primeAuxFSecondDeriv`,
  `Papers.arxiv_2606_06068.primeAuxFSecondDeriv_eq`,
  `Papers.arxiv_2606_06068.hasDerivAt_primeAuxF`,
  `Papers.arxiv_2606_06068.hasDerivAt_primeAuxFDeriv`,
  `Papers.arxiv_2606_06068.deriv_primeAuxF`,
  `Papers.arxiv_2606_06068.deriv_deriv_primeAuxF`,
  `Papers.arxiv_2606_06068.primeAuxF_sub_le`,
  `Papers.arxiv_2606_06068.primeAuxF_sub_ge`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

/-- Weighted exponential sum over all prime numbers:
$\sum_{p \in \mathcal{P}} p \, e^{-\delta p}$. -/
noncomputable def primeExpWeightSum (δ : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (p : ℝ) * Real.exp (-δ * p)

/-- Definitional unfolding of `primeExpWeightSum`. -/
theorem primeExpWeightSum_def (δ : ℝ) :
    primeExpWeightSum δ = ∑' p : Nat.Primes, (p : ℝ) * Real.exp (-δ * p) := by
  rfl

/-- Summability of the prime exponential weight series for every $\delta > 0$. -/
theorem summable_primeExpWeightSum {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) * Real.exp (-δ * p)) := by
  have hnorm : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-δ * n)) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun n ↦ ?_
    rw [pow_one, ← Real.exp_nat_mul]
    ring_nf
  exact hnat.comp_injective Subtype.val_injective

private noncomputable def nthPrimeEquiv : ℕ ≃ Nat.Primes where
  toFun m := ⟨Nat.nth Nat.Prime m, Nat.prime_nth_prime m⟩
  invFun p := Nat.count Nat.Prime p
  left_inv m := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
  right_inv p := Subtype.ext (Nat.nth_count p.2)

/-- Reindexing `primeExpWeightSum` along the strict monotone prime enumeration
`Nat.nth Nat.Prime`. -/
theorem primeExpWeightSum_eq_tsum_nth (δ : ℝ) :
    primeExpWeightSum δ =
      ∑' m : ℕ, (Nat.nth Nat.Prime m : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime m) := by
  rw [primeExpWeightSum_def, ← nthPrimeEquiv.tsum_eq]
  rfl

private lemma summable_nth_prime_exp {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime m)) := by
  have hnorm : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-δ * n)) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun n ↦ ?_
    rw [pow_one, ← Real.exp_nat_mul]
    ring_nf
  exact hnat.comp_injective (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

private lemma tendsto_log_div_rpow_two_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y ^ 2) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop two_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_two] using h

private lemma tendsto_inv_one_div_atTop :
    Tendsto (fun η : ℝ ↦ 1 / η) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private lemma tendsto_log_inv_atTop :
    Tendsto (fun η : ℝ ↦ Real.log (1 / η)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_one_div_atTop

private lemma tendsto_scaled_tsum_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦
      (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-(c * δ) * m * Real.log m)) /
        (1 / (δ ^ 2 * Real.log (1 / δ))))
      (𝓝[>] 0) (𝓝 (1 / c ^ 2)) := by
  have h_scale_nhds : Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝 (c * 0)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul c
      simpa only [mul_zero] using h0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos hc hδ
  have hne : ∀ᶠ η : ℝ in 𝓝[>] 0, 1 / (η ^ 2 * Real.log (1 / η)) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0]
      with η hη hlog
    exact (div_pos one_pos (mul_pos (sq_pos_of_pos hη) hlog)).ne'
  have h1 := ((isEquivalent_iff_tendsto_one hne).mp tsum_mul_log_exp_isEquivalent).comp h_scale_nhds
  have h_log_c :
      Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) / Real.log (1 / (c * δ))) (𝓝[>] 0) (𝓝 1) := by
    have h_sub : Tendsto (fun δ : ℝ ↦ 1 - Real.log c / Real.log (1 / δ))
        (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_inv_atTop)
    rw [sub_zero] at h_sub
    have h_inv := h_sub.inv₀ one_ne_zero
    rw [inv_one] at h_inv
    refine h_inv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_log_inv_atTop.eventually_gt_atTop (max 0 (Real.log c))] with δ hδ hlog
    have hδ_pos : 0 < δ := hδ
    have hlog_pos : 0 < Real.log (1 / δ) := lt_of_le_of_lt (le_max_left _ _) hlog
    have hrew : 1 / (c * δ) = (1 / δ) / c := by ring
    rw [hrew, Real.log_div (one_div_pos.mpr hδ_pos).ne' hc.ne']
    have hdiff_ne : Real.log (1 / δ) - Real.log c ≠ 0 := by
      have := lt_of_le_of_lt (le_max_right 0 (Real.log c)) hlog
      linarith
    field_simp [hlog_pos.ne', hdiff_ne]
  have h_prod := (h1.mul h_log_c).const_mul (1 / c ^ 2)
  simp only [mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_inv_atTop.eventually_gt_atTop (max 0 (Real.log c))] with δ hδ hlog
  have hδ_pos : 0 < δ := hδ
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_le_of_lt (le_max_left _ _) hlog
  have hlog_c_pos : 0 < Real.log (1 / (c * δ)) := by
    have hrew : 1 / (c * δ) = (1 / δ) / c := by ring
    rw [hrew, Real.log_div (one_div_pos.mpr hδ_pos).ne' hc.ne']
    have := lt_of_le_of_lt (le_max_right 0 (Real.log c)) hlog
    linarith
  dsimp only [Function.comp_apply, Pi.div_apply]
  set S : ℝ := ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-(c * δ) * m * Real.log m)
  have hlog_eq : Real.log (1 / (c * δ)) = Real.log (1 / δ) - Real.log c := by
    have hrew : 1 / (c * δ) = (1 / δ) / c := by ring
    rw [hrew, Real.log_div (one_div_pos.mpr hδ_pos).ne' hc.ne']
  have hdiff_ne : Real.log (1 / δ) - Real.log c ≠ 0 := by rw [← hlog_eq]; exact hlog_c_pos.ne'
  rw [hlog_eq]
  field_simp [hc.ne', hδ_pos.ne', hlog_pos.ne', hdiff_ne]

private lemma primeExpWeightSum_le_scaled {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hbd : ∀ m : ℕ, N₀ ≤ m →
      (1 - γ) * ((m : ℝ) * Real.log m) ≤ (Nat.nth Nat.Prime m : ℝ) ∧
        (Nat.nth Nat.Prime m : ℝ) ≤ (1 + γ) * ((m : ℝ) * Real.log m))
    {δ : ℝ} (hδ : 0 < δ) :
    primeExpWeightSum δ ≤
      (∑ m ∈ Finset.range N₀, (Nat.nth Nat.Prime m : ℝ)) +
        (1 + γ) * ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m) := by
  have hsum_p : Summable (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ) *
      Real.exp (-δ * Nat.nth Nat.Prime m)) :=
    summable_nth_prime_exp hδ
  obtain ⟨b_up, hb_up1, hb_up_eq⟩ := exists_mul_log_eq_inv (mul_pos (sub_pos.mpr hγ1) hδ)
  obtain ⟨_, _, _, hsum_f⟩ :=
    mul_log_exp_monotone_antitone_bounds (mul_pos (sub_pos.mpr hγ1) hδ) hb_up1 hb_up_eq
  rw [primeExpWeightSum_eq_tsum_nth δ, ← hsum_p.sum_add_tsum_nat_add N₀]
  have hhead :
      (∑ m ∈ Finset.range N₀, (Nat.nth Nat.Prime m : ℝ) *
        Real.exp (-δ * Nat.nth Nat.Prime m)) ≤
        ∑ m ∈ Finset.range N₀, (Nat.nth Nat.Prime m : ℝ) := by
    refine Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _)
  have htail1 :
      (∑' k : ℕ, (Nat.nth Nat.Prime (k + N₀) : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime (k + N₀))) ≤
        ∑' k : ℕ, (1 + γ) * (((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) *
          Real.exp (-((1 - γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ))) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_p.comp_injective (add_left_injective N₀))
      ((hsum_f.comp_injective (add_left_injective N₀)).mul_left (1 + γ))
    obtain ⟨hlo_k, hhi_k⟩ := hbd (k + N₀) (Nat.le_add_left N₀ k)
    have hexp_le : Real.exp (-δ * Nat.nth Nat.Prime (k + N₀)) ≤
        Real.exp (-((1 - γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmlog_nn : 0 ≤ ((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg
          (by exact_mod_cast le_trans (by omega : 1 ≤ N₀) (Nat.le_add_left N₀ k)))
    calc (Nat.nth Nat.Prime (k + N₀) : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime (k + N₀))
        ≤ ((1 + γ) * (((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ))) *
            Real.exp (-((1 - γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ)) :=
          mul_le_mul hhi_k hexp_le (Real.exp_pos _).le (mul_nonneg (by linarith) hmlog_nn)
      _ = (1 + γ) * (((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) *
            Real.exp (-((1 - γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ))) := by ring
  rw [tsum_mul_left] at htail1
  have hhead_nn : 0 ≤ ∑ m ∈ Finset.range N₀,
      (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m) := by
    refine Finset.sum_nonneg fun m _ ↦ ?_
    rcases m with _ | m
    · simp
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))) (Real.exp_pos _).le
  have htail2 : (∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) *
        Real.exp (-((1 - γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ))) ≤
      ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m) := by
    rw [← hsum_f.sum_add_tsum_nat_add N₀]
    linarith
  have htail : (∑' k : ℕ, (Nat.nth Nat.Prime (k + N₀) : ℝ) *
        Real.exp (-δ * Nat.nth Nat.Prime (k + N₀))) ≤
      (1 + γ) * ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m) :=
    htail1.trans (mul_le_mul_of_nonneg_left htail2 (by linarith))
  linarith

private lemma scaled_le_primeExpWeightSum {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N₀ : ℕ}
    (hbd : ∀ m : ℕ, N₀ ≤ m →
      (1 - γ) * ((m : ℝ) * Real.log m) ≤ (Nat.nth Nat.Prime m : ℝ) ∧
        (Nat.nth Nat.Prime m : ℝ) ≤ (1 + γ) * ((m : ℝ) * Real.log m))
    {δ : ℝ} (hδ : 0 < δ) :
    (1 - γ) * (∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 + γ) * δ) * m * Real.log m)) -
        (∑ m ∈ Finset.range N₀, (1 - γ) * ((m : ℝ) * Real.log m)) ≤
      primeExpWeightSum δ := by
  have hsum_p : Summable (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ) *
      Real.exp (-δ * Nat.nth Nat.Prime m)) :=
    summable_nth_prime_exp hδ
  obtain ⟨b_lo, hb_lo1, hb_lo_eq⟩ := exists_mul_log_eq_inv (mul_pos (by linarith : 0 < 1 + γ) hδ)
  obtain ⟨_, _, _, hsum_f⟩ :=
    mul_log_exp_monotone_antitone_bounds (mul_pos (by linarith : 0 < 1 + γ) hδ) hb_lo1 hb_lo_eq
  rw [primeExpWeightSum_eq_tsum_nth δ, ← hsum_p.sum_add_tsum_nat_add N₀]
  have hhead_nn : 0 ≤ ∑ m ∈ Finset.range N₀,
      (Nat.nth Nat.Prime m : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime m) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have htail_ge :
      (1 - γ) * (∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) *
          Real.exp (-((1 + γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ))) ≤
        ∑' k : ℕ, (Nat.nth Nat.Prime (k + N₀) : ℝ) *
          Real.exp (-δ * Nat.nth Nat.Prime (k + N₀)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((hsum_f.comp_injective (add_left_injective N₀)).mul_left (1 - γ))
      (hsum_p.comp_injective (add_left_injective N₀))
    obtain ⟨hlo_k, hhi_k⟩ := hbd (k + N₀) (Nat.le_add_left N₀ k)
    have hexp_ge :
        Real.exp (-((1 + γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ)) ≤
          Real.exp (-δ * Nat.nth Nat.Prime (k + N₀)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - γ) * (((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ) *
            Real.exp (-((1 + γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ)))
        = ((1 - γ) * (((k + N₀ : ℕ) : ℝ) * Real.log (k + N₀ : ℕ))) *
            Real.exp (-((1 + γ) * δ) * (k + N₀ : ℕ) * Real.log (k + N₀ : ℕ)) := by ring
      _ ≤ (Nat.nth Nat.Prime (k + N₀) : ℝ) * Real.exp (-δ * Nat.nth Nat.Prime (k + N₀)) :=
          mul_le_mul hlo_k hexp_ge (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hsplit_lo := congrArg ((1 - γ) * ·) (hsum_f.sum_add_tsum_nat_add N₀)
  rw [mul_add] at hsplit_lo
  have hhead_f_le :
      (1 - γ) * (∑ m ∈ Finset.range N₀,
          (m : ℝ) * Real.log m * Real.exp (-((1 + γ) * δ) * m * Real.log m)) ≤
        ∑ m ∈ Finset.range N₀, (1 - γ) * ((m : ℝ) * Real.log m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rcases m with _ | m
    · simp
    · have hexp_le1 : Real.exp (-((1 + γ) * δ) * (m + 1 : ℕ) * Real.log (m + 1 : ℕ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
        have h1 : 0 ≤ (1 + γ) * δ * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
          positivity
        linarith
      have hmlog_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))
      calc (1 - γ) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) *
              Real.exp (-((1 + γ) * δ) * (m + 1 : ℕ) * Real.log ((m + 1 : ℕ) : ℝ)))
          = ((1 - γ) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) *
              Real.exp (-((1 + γ) * δ) * (m + 1 : ℕ) * Real.log ((m + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (1 - γ) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
            mul_le_of_le_one_right (mul_nonneg (by linarith) hmlog_nn) hexp_le1
  linarith

private lemma tendsto_primeExpWeightSum_div :
    Tendsto (fun δ : ℝ ↦ primeExpWeightSum δ / (δ ^ (-2 : ℤ) / Real.log (1 / δ)))
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_upper_cont : Tendsto (fun γ : ℝ ↦ (1 + γ) / (1 - γ) ^ 2) (𝓝 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun γ : ℝ ↦ (1 + γ) / (1 - γ) ^ 2) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa only [add_zero, sub_zero, one_pow, div_one] using h0.tendsto
  have h_lower_cont : Tendsto (fun γ : ℝ ↦ (1 - γ) / (1 + γ) ^ 2) (𝓝 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun γ : ℝ ↦ (1 - γ) / (1 + γ) ^ 2) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa only [sub_zero, add_zero, one_pow, div_one] using h0.tendsto
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.tendsto_nhds_nhds.mp h_upper_cont (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.tendsto_nhds_nhds.mp h_lower_cont (ε / 2) (half_pos hε)
  let γ : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγ_r₁ : dist γ 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₁_pos)
  have hγ_r₂ : dist γ 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr₂_pos)
  have hγ_up : (1 + γ) / (1 - γ) ^ 2 < 1 + ε / 2 := by
    have h := hr₁ hγ_r₁; rw [Real.dist_eq, abs_lt] at h; linarith
  have hγ_lo : 1 - ε / 2 < (1 - γ) / (1 + γ) ^ 2 := by
    have h := hr₂ hγ_r₂; rw [Real.dist_eq, abs_lt] at h; linarith
  have h_pnt_ratio :
      Tendsto (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ) / ((m : ℝ) * Real.log m)) atTop (𝓝 1) := by
    have hne : ∀ᶠ m : ℕ in atTop, (m : ℝ) * Real.log m ≠ 0 := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      exact (mul_pos (by exact_mod_cast (by omega : 0 < m))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))).ne'
    exact (isEquivalent_iff_tendsto_one hne).mp nth_prime_isEquivalent_mul_log
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h_pnt_ratio) γ hγ_pos)
  let N₀ : ℕ := max 2 N₁
  have hN₀_bounds : ∀ m : ℕ, N₀ ≤ m →
      (1 - γ) * ((m : ℝ) * Real.log m) ≤ (Nat.nth Nat.Prime m : ℝ) ∧
        (Nat.nth Nat.Prime m : ℝ) ≤ (1 + γ) * ((m : ℝ) * Real.log m) := by
    intro m hm
    have hm2 : 2 ≤ m := (le_max_left 2 N₁).trans hm
    have hmlog_pos : 0 < (m : ℝ) * Real.log m :=
      mul_pos (by exact_mod_cast (by omega : 0 < m))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
    have hdist := hN₁ m ((le_max_right 2 N₁).trans hm)
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨(le_div_iff₀ hmlog_pos).mp (by linarith [hdist.1]),
      (div_le_iff₀ hmlog_pos).mp (by linarith [hdist.2])⟩
  let C_head_p : ℝ := ∑ m ∈ Finset.range N₀, (Nat.nth Nat.Prime m : ℝ)
  let C_head_f : ℝ := ∑ m ∈ Finset.range N₀, (1 - γ) * ((m : ℝ) * Real.log m)
  have h_denom_zero : Tendsto (fun δ : ℝ ↦ δ ^ 2 * Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_log_div_rpow_two_atTop.comp tendsto_inv_one_div_atTop).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    dsimp only [Function.comp_apply]
    field_simp [hδ_pos.ne']
  have h_up_lim :
      Tendsto (fun δ : ℝ ↦
        (1 + γ) * ((∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m)) /
          (1 / (δ ^ 2 * Real.log (1 / δ)))) + C_head_p * (δ ^ 2 * Real.log (1 / δ)))
        (𝓝[>] 0) (𝓝 ((1 + γ) * (1 / (1 - γ) ^ 2) + C_head_p * 0)) :=
    ((tendsto_scaled_tsum_div (by linarith : 0 < 1 - γ)).const_mul (1 + γ)).add
      (h_denom_zero.const_mul C_head_p)
  have h_lo_lim :
      Tendsto (fun δ : ℝ ↦
        (1 - γ) * ((∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 + γ) * δ) * m * Real.log m)) /
          (1 / (δ ^ 2 * Real.log (1 / δ)))) - C_head_f * (δ ^ 2 * Real.log (1 / δ)))
        (𝓝[>] 0) (𝓝 ((1 - γ) * (1 / (1 + γ) ^ 2) - C_head_f * 0)) :=
    ((tendsto_scaled_tsum_div (by linarith : 0 < 1 + γ)).const_mul (1 - γ)).sub
      (h_denom_zero.const_mul C_head_f)
  have h_up_target : (1 + γ) * (1 / (1 - γ) ^ 2) + C_head_p * 0 < 1 + ε := by
    rw [mul_one_div, mul_zero, add_zero]
    linarith
  have h_lo_target : 1 - ε < (1 - γ) * (1 / (1 + γ) ^ 2) - C_head_f * 0 := by
    rw [mul_one_div, mul_zero, sub_zero]
    linarith
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0,
    h_up_lim.eventually (Iio_mem_nhds h_up_target),
    h_lo_lim.eventually (Ioi_mem_nhds h_lo_target)]
    with δ hδ hlog hup_ev hlo_ev
  have hδ_pos : 0 < δ := hδ
  have hden_eq : δ ^ (-2 : ℤ) / Real.log (1 / δ) = 1 / (δ ^ 2 * Real.log (1 / δ)) := by
    rw [zpow_neg, zpow_two]
    field_simp [hδ_pos.ne', hlog.ne']
  have hden_pos : 0 < 1 / (δ ^ 2 * Real.log (1 / δ)) :=
    div_pos one_pos (mul_pos (sq_pos_of_pos hδ_pos) hlog)
  have h_p_le := primeExpWeightSum_le_scaled hγ_pos hγ_lt1 (le_max_left 2 N₁) hN₀_bounds hδ_pos
  have h_p_ge := scaled_le_primeExpWeightSum hγ_pos hγ_lt1 hN₀_bounds hδ_pos
  have hdiv_up : primeExpWeightSum δ / (1 / (δ ^ 2 * Real.log (1 / δ))) < 1 + ε := by
    have h1 := div_le_div_of_nonneg_right h_p_le hden_pos.le
    set S_up : ℝ := ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 - γ) * δ) * m * Real.log m)
    have hrew : (C_head_p + (1 + γ) * S_up) / (1 / (δ ^ 2 * Real.log (1 / δ))) =
        (1 + γ) * (S_up / (1 / (δ ^ 2 * Real.log (1 / δ)))) +
          C_head_p * (δ ^ 2 * Real.log (1 / δ)) := by
      field_simp [hδ_pos.ne', hlog.ne']
      ring
    rw [hrew] at h1
    exact lt_of_le_of_lt h1 hup_ev
  have hdiv_lo : 1 - ε < primeExpWeightSum δ / (1 / (δ ^ 2 * Real.log (1 / δ))) := by
    have h1 := div_le_div_of_nonneg_right h_p_ge hden_pos.le
    set S_lo : ℝ := ∑' m : ℕ, (m : ℝ) * Real.log m * Real.exp (-((1 + γ) * δ) * m * Real.log m)
    have hrew : ((1 - γ) * S_lo - C_head_f) / (1 / (δ ^ 2 * Real.log (1 / δ))) =
        (1 - γ) * (S_lo / (1 / (δ ^ 2 * Real.log (1 / δ)))) -
          C_head_f * (δ ^ 2 * Real.log (1 / δ)) := by
      field_simp [hδ_pos.ne', hlog.ne']
    rw [hrew] at h1
    exact lt_of_lt_of_le hlo_ev h1
  rw [hden_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Prime exponential sum asymptotic**:
$\sum_{p \in \mathcal{P}} p e^{-\delta p} \sim \delta^{-2} / \log(1 / \delta)$ as
$\delta \to 0^+$. -/
theorem primeExpWeightSum_isEquivalent :
    primeExpWeightSum ~[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦ δ ^ (-2 : ℤ) / Real.log (1 / δ) := by
  exact isEquivalent_of_tendsto_one tendsto_primeExpWeightSum_div

/-- Explicit $\varepsilon$-$\delta_0$ upper bound form of `\label{lem:prime_sum}`: for every
$\varepsilon > 0$, there exists $\delta_0 > 0$ such that for all $0 < \delta < \delta_0$,
$\sum_{p \in \mathcal{P}} p e^{-\delta p} \le \frac{1 + \varepsilon}{\delta^2 \log(1 / \delta)}$. -/
theorem exists_primeExpWeightSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      primeExpWeightSum δ ≤ (1 + ε) / (δ ^ 2 * Real.log (1 / δ)) := by
  have h_log_pos := tendsto_log_inv_atTop.eventually_gt_atTop 0
  have h_lim := (Metric.tendsto_nhds.mp tendsto_primeExpWeightSum_div) ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h_log_pos.and h_lim)
  refine ⟨r, hr_pos, fun δ hδ0 hδr ↦ ?_⟩
  have hmem : δ ∈ Metric.ball 0 r ∩ Ioi 0 := by
    refine ⟨?_, hδ0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact hδr
  obtain ⟨hlog, hdist⟩ := hr hmem
  rw [Real.dist_eq, abs_lt] at hdist
  have hden_eq : δ ^ (-2 : ℤ) / Real.log (1 / δ) = 1 / (δ ^ 2 * Real.log (1 / δ)) := by
    rw [zpow_neg, zpow_two]
    field_simp [hδ0.ne', hlog.ne']
  rw [hden_eq] at hdist
  have hden_pos : 0 < 1 / (δ ^ 2 * Real.log (1 / δ)) :=
    div_pos one_pos (mul_pos (sq_pos_of_pos hδ0) hlog)
  have hsub_le : primeExpWeightSum δ / (1 / (δ ^ 2 * Real.log (1 / δ))) ≤ 1 + ε := by
    linarith [hdist.2]
  have hle := (div_le_iff₀ hden_pos).mp hsub_le
  calc primeExpWeightSum δ
      ≤ (1 + ε) * (1 / (δ ^ 2 * Real.log (1 / δ))) := hle
    _ = (1 + ε) / (δ ^ 2 * Real.log (1 / δ)) := by ring

/-- Explicit $\varepsilon$-$\delta_0$ lower bound form of `\label{lem:prime_sum}`: for every
$\varepsilon > 0$, there exists $\delta_0 > 0$ such that for all $0 < \delta < \delta_0$,
$\frac{1 - \varepsilon}{\delta^2 \log(1 / \delta)} \le \sum_{p \in \mathcal{P}} p e^{-\delta p}$. -/
theorem exists_le_primeExpWeightSum {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (1 - ε) / (δ ^ 2 * Real.log (1 / δ)) ≤ primeExpWeightSum δ := by
  have h_log_pos := tendsto_log_inv_atTop.eventually_gt_atTop 0
  have h_lim := (Metric.tendsto_nhds.mp tendsto_primeExpWeightSum_div) ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h_log_pos.and h_lim)
  refine ⟨r, hr_pos, fun δ hδ0 hδr ↦ ?_⟩
  have hmem : δ ∈ Metric.ball 0 r ∩ Ioi 0 := by
    refine ⟨?_, hδ0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact hδr
  obtain ⟨hlog, hdist⟩ := hr hmem
  rw [Real.dist_eq, abs_lt] at hdist
  have hden_eq : δ ^ (-2 : ℤ) / Real.log (1 / δ) = 1 / (δ ^ 2 * Real.log (1 / δ)) := by
    rw [zpow_neg, zpow_two]
    field_simp [hδ0.ne', hlog.ne']
  rw [hden_eq] at hdist
  have hden_pos : 0 < 1 / (δ ^ 2 * Real.log (1 / δ)) :=
    div_pos one_pos (mul_pos (sq_pos_of_pos hδ0) hlog)
  have hle_sub : 1 - ε ≤ primeExpWeightSum δ / (1 / (δ ^ 2 * Real.log (1 / δ))) := by
    linarith [hdist.1]
  have hge := (le_div_iff₀ hden_pos).mp hle_sub
  calc (1 - ε) / (δ ^ 2 * Real.log (1 / δ))
      = (1 - ε) * (1 / (δ ^ 2 * Real.log (1 / δ))) := by ring
    _ ≤ primeExpWeightSum δ := hge

/-! ### Auxiliary Function $f(x) = \sqrt{x / \log(10 x)}$ and Taylor Bounds -/

/-- Auxiliary function $f(x) = \sqrt{x / \log(10 x)}$ (with $f(0) = 0$) from Section 5 of
Cohen Antonir and Shapira (`arXiv:2606.06068v1`). -/
noncomputable def primeAuxF (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.sqrt (x / Real.log (10 * x))

/-- Definitional unfolding of `primeAuxF`. -/
theorem primeAuxF_def (x : ℝ) :
    primeAuxF x = if x = 0 then 0 else Real.sqrt (x / Real.log (10 * x)) := by
  rfl

/-- Value of `primeAuxF` at zero: $f(0) = 0$. -/
@[simp, grind =]
theorem primeAuxF_zero : primeAuxF 0 = 0 := by
  simp [primeAuxF]

/-- Formula $f(x) = \sqrt{x / \log(10 x)}$ for `primeAuxF` at $x \ne 0$. -/
theorem primeAuxF_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    primeAuxF x = Real.sqrt (x / Real.log (10 * x)) := by
  simp [primeAuxF, hx]

/-- First derivative $f'(x) = \frac{1 - 1 / \log(10 x)}{2 \sqrt{x \log(10 x)}}$ of `primeAuxF` for
$x > 1 / 10$. -/
noncomputable def primeAuxFDeriv (x : ℝ) : ℝ :=
  (1 - 1 / Real.log (10 * x)) / (2 * Real.sqrt (x * Real.log (10 * x)))

/-- Definitional unfolding of `primeAuxFDeriv`. -/
theorem primeAuxFDeriv_def (x : ℝ) :
    primeAuxFDeriv x = (1 - 1 / Real.log (10 * x)) / (2 * Real.sqrt (x * Real.log (10 * x))) := by
  rfl

/-- Second derivative $f''(x) = \frac{3 - \log^2(10 x)}{4 x^{3 / 2} \log^{5 / 2}(10 x)}$ of
`primeAuxF` for $x > 1 / 10$. -/
noncomputable def primeAuxFSecondDeriv (x : ℝ) : ℝ :=
  (3 - (Real.log (10 * x)) ^ 2) / (4 * x ^ (3 / 2 : ℝ) * (Real.log (10 * x)) ^ (5 / 2 : ℝ))

/-- Definitional unfolding of `primeAuxFSecondDeriv`. -/
theorem primeAuxFSecondDeriv_def (x : ℝ) :
    primeAuxFSecondDeriv x =
      (3 - (Real.log (10 * x)) ^ 2) /
        (4 * x ^ (3 / 2 : ℝ) * (Real.log (10 * x)) ^ (5 / 2 : ℝ)) := by
  rfl

/-- Alternative expression $f''(x) = \frac{-1 + 3 / \log^2(10 x)}{4 x \sqrt{x \log(10 x)}}$ for
`primeAuxFSecondDeriv` used in Section 6 (line 605) of `arXiv:2606.06068v1`. -/
theorem primeAuxFSecondDeriv_eq {x : ℝ} (hx : 1 / 10 < x) :
    primeAuxFSecondDeriv x =
      (-1 + 3 / (Real.log (10 * x)) ^ 2) / (4 * x * Real.sqrt (x * Real.log (10 * x))) := by
  have hx0 : 0 < x := by linarith
  have h10x : 1 < 10 * x := by linarith
  have hlog : 0 < Real.log (10 * x) := Real.log_pos h10x
  have hxr : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hlr : (Real.log (10 * x)) ^ (5 / 2 : ℝ) =
      (Real.log (10 * x)) ^ 2 * Real.sqrt (Real.log (10 * x)) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hlog, Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  rw [primeAuxFSecondDeriv_def, hxr, hlr, Real.sqrt_mul hx0.le]
  have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hsql : Real.sqrt (Real.log (10 * x)) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
  have hlog_ne : Real.log (10 * x) ≠ 0 := hlog.ne'
  have hx_ne : x ≠ 0 := hx0.ne'
  field_simp
  ring

/-- Positivity of `primeAuxFDeriv` for $x > e / 10$. -/
theorem primeAuxFDeriv_pos {x : ℝ} (hx : Real.exp 1 / 10 < x) :
    0 < primeAuxFDeriv x := by
  have hx0 : 0 < x := by
    have := Real.exp_pos 1
    linarith
  have h10x : Real.exp 1 < 10 * x := by linarith
  have hlog1 : 1 < Real.log (10 * x) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h10x
  have hlog0 : 0 < Real.log (10 * x) := by linarith
  have hnum : 0 < 1 - 1 / Real.log (10 * x) := by
    rw [sub_pos, div_lt_one hlog0]
    exact hlog1
  have hden : 0 < 2 * Real.sqrt (x * Real.log (10 * x)) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hx0 hlog0))
  exact div_pos hnum hden

/-- Negativity of `primeAuxFSecondDeriv` for $x > e^{\sqrt{3}} / 10$. -/
theorem primeAuxFSecondDeriv_neg {x : ℝ} (hx : Real.exp (Real.sqrt 3) / 10 < x) :
    primeAuxFSecondDeriv x < 0 := by
  have hx0 : 0 < x := by
    have := Real.exp_pos (Real.sqrt 3)
    linarith
  have h10x : Real.exp (Real.sqrt 3) < 10 * x := by linarith
  have hlog_gt : Real.sqrt 3 < Real.log (10 * x) := by
    rw [← Real.log_exp (Real.sqrt 3)]
    exact Real.log_lt_log (Real.exp_pos _) h10x
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlog0 : 0 < Real.log (10 * x) := hsqrt3_pos.trans hlog_gt
  have hsq : 3 < (Real.log (10 * x)) ^ 2 := by
    calc (3 : ℝ) = (Real.sqrt 3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < (Real.log (10 * x)) ^ 2 := sq_lt_sq' (by linarith) hlog_gt
  have hnum : 3 - (Real.log (10 * x)) ^ 2 < 0 := by linarith
  have hden : 0 < 4 * x ^ (3 / 2 : ℝ) * (Real.log (10 * x)) ^ (5 / 2 : ℝ) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0 _)) (Real.rpow_pos_of_pos hlog0 _)
  exact div_neg_of_neg_of_pos hnum hden

/-- First derivative of `primeAuxF` on $(1 / 10, \infty)$. -/
theorem hasDerivAt_primeAuxF {x : ℝ} (hx : 1 / 10 < x) :
    HasDerivAt primeAuxF (primeAuxFDeriv x) x := by
  have hx0 : 0 < x := by linarith
  have h10x_pos : 0 < 10 * x := by linarith
  have h10x_gt1 : 1 < 10 * x := by linarith
  have hlog_pos : 0 < Real.log (10 * x) := Real.log_pos h10x_gt1
  have hquot_pos : 0 < x / Real.log (10 * x) := div_pos hx0 hlog_pos
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (10 * t)) (10 / (10 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 10 * t) 10 x := by
      simpa using (hasDerivAt_id x).const_mul (10 : ℝ)
    simpa [div_eq_inv_mul, mul_comm] using h1.log h10x_pos.ne'
  have hd_quot : HasDerivAt (fun t : ℝ ↦ t / Real.log (10 * t))
      ((1 * Real.log (10 * x) - x * (10 / (10 * x))) / (Real.log (10 * x)) ^ 2) x :=
    (hasDerivAt_id x).div hd_log hlog_pos.ne'
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t / Real.log (10 * t)))
      (((1 * Real.log (10 * x) - x * (10 / (10 * x))) / (Real.log (10 * x)) ^ 2) /
        (2 * Real.sqrt (x / Real.log (10 * x)))) x :=
    hd_quot.sqrt hquot_pos.ne'
  have heq_deriv :
      ((1 * Real.log (10 * x) - x * (10 / (10 * x))) / (Real.log (10 * x)) ^ 2) /
        (2 * Real.sqrt (x / Real.log (10 * x))) = primeAuxFDeriv x := by
    rw [primeAuxFDeriv_def, Real.sqrt_div hx0.le, Real.sqrt_mul hx0.le]
    have hx_ne : x ≠ 0 := hx0.ne'
    have hlog_ne : Real.log (10 * x) ≠ 0 := hlog_pos.ne'
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hsql : Real.sqrt (Real.log (10 * x)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    have hsq_log : Real.sqrt (Real.log (10 * x)) * Real.sqrt (Real.log (10 * x)) =
        Real.log (10 * x) := Real.mul_self_sqrt hlog_pos.le
    field_simp
    nlinarith [hsq_log]
  rw [← heq_deriv]
  refine hd_sqrt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx0] with y hy
  exact primeAuxF_of_ne_zero hy.ne'

/-- Second derivative of `primeAuxF` (as the derivative of `primeAuxFDeriv`) on
$(1 / 10, \infty)$. -/
theorem hasDerivAt_primeAuxFDeriv {x : ℝ} (hx : 1 / 10 < x) :
    HasDerivAt primeAuxFDeriv (primeAuxFSecondDeriv x) x := by
  have hx0 : 0 < x := by linarith
  have h10x_pos : 0 < 10 * x := by linarith
  have h10x_gt1 : 1 < 10 * x := by linarith
  have hlog_pos : 0 < Real.log (10 * x) := Real.log_pos h10x_gt1
  have hprod_pos : 0 < x * Real.log (10 * x) := mul_pos hx0 hlog_pos
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (10 * t)) (1 / x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 10 * t) 10 x := by
      simpa using (hasDerivAt_id x).const_mul (10 : ℝ)
    refine (h1.log h10x_pos.ne').congr_deriv ?_
    have hx_ne : x ≠ 0 := hx0.ne'
    field_simp
  have hd_num : HasDerivAt (fun t : ℝ ↦ 1 - 1 / Real.log (10 * t))
      ((1 / x) / (Real.log (10 * x)) ^ 2) x := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.log (10 * t))⁻¹)
        (-(1 / x) / (Real.log (10 * x)) ^ 2) x := hd_log.inv hlog_pos.ne'
    have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hinv
    simpa only [one_div, zero_sub, neg_div, neg_neg] using hsub
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * Real.log (10 * t))
      (1 * Real.log (10 * x) + x * (1 / x)) x :=
    (hasDerivAt_id x).mul hd_log
  have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (t * Real.log (10 * t)))
      (2 * ((1 * Real.log (10 * x) + x * (1 / x)) /
        (2 * Real.sqrt (x * Real.log (10 * x))))) x := by
    have hsq := (Real.hasDerivAt_sqrt hprod_pos.ne').comp x hd_prod
    have hsq' : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t * Real.log (10 * t)))
        ((1 * Real.log (10 * x) + x * (1 / x)) / (2 * Real.sqrt (x * Real.log (10 * x)))) x :=
      hsq.congr_deriv (by ring)
    exact hsq'.const_mul 2
  have hden_ne : 2 * Real.sqrt (x * Real.log (10 * x)) ≠ 0 :=
    (mul_pos two_pos (Real.sqrt_pos.mpr hprod_pos)).ne'
  have hd_div := hd_num.div hd_den hden_ne
  refine hd_div.congr_deriv ?_
  rw [primeAuxFSecondDeriv_eq hx]
  simp_rw [Real.sqrt_mul hx0.le]
  have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hsql : Real.sqrt (Real.log (10 * x)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  have hsq_l : Real.sqrt (Real.log (10 * x)) ^ 2 = Real.log (10 * x) := Real.sq_sqrt hlog_pos.le
  have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  rw [← hsq_l]
  generalize Real.sqrt (Real.log (10 * x)) = sl at hsql hsq_x ⊢
  rw [← hsq_x]
  generalize Real.sqrt x = sx at hsqx ⊢
  have hden1 : 2 * (sx * sl) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hsqx hsql)
  have hx_ne : sx ^ 2 ≠ 0 := pow_ne_zero 2 hsqx
  have hl_ne : sl ^ 2 ≠ 0 := pow_ne_zero 2 hsql
  field_simp
  simp only [Real.sq_sqrt (sq_nonneg _)]
  ring

/-- Value of `deriv primeAuxF` on $(1 / 10, \infty)$. -/
theorem deriv_primeAuxF {x : ℝ} (hx : 1 / 10 < x) :
    deriv primeAuxF x = primeAuxFDeriv x := by
  exact (hasDerivAt_primeAuxF hx).deriv

/-- Value of the second derivative `deriv (deriv primeAuxF)` on $(1 / 10, \infty)$. -/
theorem deriv_deriv_primeAuxF {x : ℝ} (hx : 1 / 10 < x) :
    deriv (deriv primeAuxF) x = primeAuxFSecondDeriv x := by
  have hev : deriv primeAuxF =ᶠ[𝓝 x] primeAuxFDeriv := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (hasDerivAt_primeAuxF hy).deriv
  exact ((hasDerivAt_primeAuxFDeriv hx).congr_of_eventuallyEq hev).deriv

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  rw [Real.log_ten_eq]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma exp_sqrt_three_div_ten_lt_one : Real.exp (Real.sqrt 3) / 10 < 1 := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hexp : Real.exp (Real.sqrt 3) < Real.exp (Real.log 10) :=
    Real.exp_lt_exp.mpr (hsq.trans log_ten_gt_two)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 10)] at hexp
  linarith

/-- First-order Taylor upper bound for `primeAuxF` (`\label{lem:Taylor_series}`, first part):
for all $0 \le x \le m - 1$ (which implies $m \ge 1$), $f(m - x) \le f(m) - x f'(m)$. -/
theorem primeAuxF_sub_le {m x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m - 1) :
    primeAuxF (m - x) ≤ primeAuxF m - x * primeAuxFDeriv m := by
  have hmx1 : 1 ≤ m - x := by linarith
  have hc_lt_one : Real.exp (Real.sqrt 3) / 10 < 1 := exp_sqrt_three_div_ten_lt_one
  let g : ℝ → ℝ := fun t ↦ primeAuxF (m - t) - (primeAuxF m - t * primeAuxFDeriv m)
  have hg_deriv : ∀ t ∈ Icc 0 x,
      HasDerivAt g (-primeAuxFDeriv (m - t) + primeAuxFDeriv m) t := by
    intro t ht
    have hmt : 1 / 10 < m - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u ↦ primeAuxF (m - u)) (-primeAuxFDeriv (m - t)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ m - u) (-1) t := by
        convert (hasDerivAt_const t m).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · ring
      have hcomp := (hasDerivAt_primeAuxF hmt).comp t hsub
      simpa only [Function.comp_def, mul_neg_one] using hcomp
    have hd2 : HasDerivAt (fun u ↦ primeAuxF m - u * primeAuxFDeriv m) (-primeAuxFDeriv m) t := by
      have hmul : HasDerivAt (fun u ↦ u * primeAuxFDeriv m) (1 * primeAuxFDeriv m) t :=
        (hasDerivAt_id t).mul_const (primeAuxFDeriv m)
      convert (hasDerivAt_const t (primeAuxF m)).sub hmul using 1
      ring
    convert hd1.sub hd2 using 1
    ring
  have hf'_anti : AntitoneOn primeAuxFDeriv (Icc (m - x) m) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := primeAuxFSecondDeriv)
      (convex_Icc (m - x) m) ?_ ?_ ?_
    · intro z hz
      have hz10 : 1 / 10 < z := by linarith [hz.1]
      exact (hasDerivAt_primeAuxFDeriv hz10).continuousAt.continuousWithinAt
    · intro z hz
      have hz_mem : z ∈ Icc (m - x) m := interior_subset hz
      have hz10 : 1 / 10 < z := by linarith [hz_mem.1]
      exact (hasDerivAt_primeAuxFDeriv hz10).hasDerivWithinAt
    · intro z hz
      have hz_mem : z ∈ Icc (m - x) m := interior_subset hz
      have hzc : Real.exp (Real.sqrt 3) / 10 < z := lt_of_lt_of_le hc_lt_one (hmx1.trans hz_mem.1)
      exact (primeAuxFSecondDeriv_neg hzc).le
  have hg_anti : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ -primeAuxFDeriv (m - t) + primeAuxFDeriv m) (convex_Icc 0 x) ?_ ?_ ?_
    · intro t ht
      exact (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc 0 x := interior_subset ht
      have hle : primeAuxFDeriv m ≤ primeAuxFDeriv (m - t) :=
        hf'_anti ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
          ⟨by linarith [hx0], le_rfl⟩ (by linarith [ht_mem.1])
      linarith
  have hgx_le : g x ≤ g 0 := hg_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma log_nine_hundred_gt_six : (6 : ℝ) < Real.log 900 := by
  have h900 : (900 : ℝ) = 3 ^ 2 * 10 ^ 2 := by norm_num
  rw [h900, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_ten_eq]
  have h3 := Real.log_three_gt_d9
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  norm_num at *
  linarith

private lemma aux_phi_monotoneOn :
    MonotoneOn (fun u : ℝ ↦ (3 - (Real.log u) ^ 2) / (Real.log u) ^ (5 / 2 : ℝ)) (Ici 900) := by
  let φ : ℝ → ℝ := fun u ↦ (3 - (Real.log u) ^ 2) / (Real.log u) ^ (5 / 2 : ℝ)
  have hderiv : ∀ u : ℝ, 900 ≤ u →
      HasDerivAt φ (((Real.log u) ^ 2 - 15) / (2 * u * (Real.log u) ^ (7 / 2 : ℝ))) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hlog_gt : 6 < Real.log u :=
      lt_of_lt_of_le log_nine_hundred_gt_six (Real.log_le_log (by norm_num) hu)
    have hlog_pos : 0 < Real.log u := by linarith
    have hd_log : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have hd_num : HasDerivAt (fun t ↦ 3 - (Real.log t) ^ 2) (0 - 2 * Real.log u * u⁻¹) u := by
      have hp : HasDerivAt (fun t ↦ (Real.log t) ^ 2) (2 * Real.log u * u⁻¹) u := by
        convert hd_log.pow 2 using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      exact (hasDerivAt_const u (3 : ℝ)).fun_sub hp
    have hd_den : HasDerivAt (fun t ↦ (Real.log t) ^ (5 / 2 : ℝ))
        ((5 / 2 : ℝ) * (Real.log u) ^ ((5 / 2 : ℝ) - 1) * u⁻¹) u :=
      (hd_log.rpow_const (Or.inl hlog_pos.ne')).congr_deriv (by ring)
    have hden_ne : (Real.log u) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    have hr1 : (Real.log u) ^ ((5 / 2 : ℝ) - 1) = (Real.log u) ^ (3 / 2 : ℝ) := by norm_num
    have hr2 : ((Real.log u) ^ (5 / 2 : ℝ)) ^ 2 = (Real.log u) ^ (5 : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log u) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
      norm_num
    have hr3 : (Real.log u) ^ (5 : ℝ) =
        (Real.log u) ^ (3 / 2 : ℝ) * (Real.log u) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_add hlog_pos]
      norm_num
    have hr4 : (Real.log u) ^ (5 / 2 : ℝ) = Real.log u * (Real.log u) ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (Real.log u)]
      rw [← Real.rpow_add hlog_pos]
      norm_num
    rw [hr1, hr2, hr3, hr4]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hr32_ne : (Real.log u) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    have hr72_ne : (Real.log u) ^ (7 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun u : ℝ ↦ ((Real.log u) ^ 2 - 15) / (2 * u * (Real.log u) ^ (7 / 2 : ℝ)))
    (convex_Ici 900) ?_ ?_ ?_
  · intro u hu
    exact (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (hderiv u (interior_subset hu)).hasDerivWithinAt
  · intro u hu
    have hu_mem : 900 ≤ u := interior_subset hu
    have hu_pos : 0 < u := by linarith
    have hlog_gt : 6 < Real.log u :=
      lt_of_lt_of_le log_nine_hundred_gt_six (Real.log_le_log (by norm_num) hu_mem)
    have hlog_pos : 0 < Real.log u := by linarith
    have hsq : 36 < (Real.log u) ^ 2 := by nlinarith
    exact div_nonneg (by linarith)
      (mul_nonneg (mul_nonneg two_pos.le hu_pos.le) (Real.rpow_nonneg hlog_pos.le _))

/-- Second-order Taylor lower bound for `primeAuxF` (`\label{lem:Taylor_series}`, second part):
for all $m > 100$ and $0 \le x \le m / 10$,
$f(m - x) \ge f(m) - x f'(m) + x^2 f''(m)$. -/
theorem primeAuxF_sub_ge {m x : ℝ} (hm : 100 < m) (hx0 : 0 ≤ x) (hxm : x ≤ m / 10) :
    primeAuxF m - x * primeAuxFDeriv m + x ^ 2 * primeAuxFSecondDeriv m ≤ primeAuxF (m - x) := by
  let g : ℝ → ℝ :=
    fun t ↦ primeAuxF (m - t) - primeAuxF m + t * primeAuxFDeriv m - t ^ 2 * primeAuxFSecondDeriv m
  let g' : ℝ → ℝ :=
    fun t ↦ -primeAuxFDeriv (m - t) + primeAuxFDeriv m - 2 * t * primeAuxFSecondDeriv m
  have hg_deriv : ∀ t ∈ Icc 0 (m / 10), HasDerivAt g (g' t) t := by
    intro t ht
    have hmt : 1 / 10 < m - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u ↦ primeAuxF (m - u)) (-primeAuxFDeriv (m - t)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ m - u) (-1) t := by
        convert (hasDerivAt_const t m).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · ring
      have hcomp := (hasDerivAt_primeAuxF hmt).comp t hsub
      simpa only [Function.comp_def, mul_neg_one] using hcomp
    have hd2 : HasDerivAt (fun u ↦ u * primeAuxFDeriv m) (1 * primeAuxFDeriv m) t :=
      (hasDerivAt_id t).mul_const (primeAuxFDeriv m)
    have hd3 : HasDerivAt (fun u ↦ u ^ 2 * primeAuxFSecondDeriv m)
        (2 * t * primeAuxFSecondDeriv m) t := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa only [mul_assoc] using hpow.mul_const (primeAuxFSecondDeriv m)
    convert ((hd1.sub (hasDerivAt_const t (primeAuxF m))).add hd2).sub hd3 using 1
    ring
  have hg'_deriv : ∀ t ∈ Icc 0 (m / 10),
      HasDerivAt g' (primeAuxFSecondDeriv (m - t) - 2 * primeAuxFSecondDeriv m) t := by
    intro t ht
    have hmt : 1 / 10 < m - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u ↦ -primeAuxFDeriv (m - u)) (primeAuxFSecondDeriv (m - t)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ m - u) (-1) t := by
        convert (hasDerivAt_const t m).sub (hasDerivAt_id t) using 1
        · ext u; simp
        · ring
      convert ((hasDerivAt_primeAuxFDeriv hmt).comp t hsub).neg using 1
      · ext u; simp
      · ring
    have hd2 : HasDerivAt (fun u ↦ 2 * u * primeAuxFSecondDeriv m)
        (2 * primeAuxFSecondDeriv m) t := by
      have hlin : HasDerivAt (fun u ↦ u * (2 * primeAuxFSecondDeriv m))
          (1 * (2 * primeAuxFSecondDeriv m)) t :=
        (hasDerivAt_id t).mul_const (2 * primeAuxFSecondDeriv m)
      refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv
        (by ring)
    convert (hd1.add (hasDerivAt_const t (primeAuxFDeriv m))).sub hd2 using 1
    ring
  have hg''_nonneg : ∀ t ∈ Icc 0 (m / 10),
      0 ≤ primeAuxFSecondDeriv (m - t) - 2 * primeAuxFSecondDeriv m := by
    intro t ht
    have hmt_ge : 9 * m / 10 ≤ m - t := by linarith [ht.2]
    have h10mt_ge : 9 * m ≤ 10 * (m - t) := by linarith
    have h9m_ge : 900 ≤ 9 * m := by linarith
    have hphi_le :
        (3 - (Real.log (9 * m)) ^ 2) / (Real.log (9 * m)) ^ (5 / 2 : ℝ) ≤
          (3 - (Real.log (10 * (m - t))) ^ 2) / (Real.log (10 * (m - t))) ^ (5 / 2 : ℝ) :=
      aux_phi_monotoneOn h9m_ge (h9m_ge.trans h10mt_ge) h10mt_ge
    have hm_pos : 0 < m := by linarith
    have hlog9m_gt6 : 6 < Real.log (9 * m) :=
      lt_of_lt_of_le log_nine_hundred_gt_six (Real.log_le_log (by norm_num) h9m_ge)
    have hlog9m_pos : 0 < Real.log (9 * m) := by linarith
    have hlog10m_gt : Real.log (9 * m) < Real.log (10 * m) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hlog10m_pos : 0 < Real.log (10 * m) := hlog9m_pos.trans hlog10m_gt
    have hb1 : -(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m)) ≤
        (3 - (Real.log (9 * m)) ^ 2) / (Real.log (9 * m)) ^ (5 / 2 : ℝ) := by
      have hlog10m_eq : Real.log (10 * m) = Real.log (9 * m) + Real.log (10 / 9) := by
        rw [← Real.log_mul (by linarith) (by norm_num)]
        congr 1
        ring
      have hlog10_9_lt : Real.log (10 / 9) < 1 / 9 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num)
        linarith
      have hratio : Real.log (10 * m) / Real.log (9 * m) ≤ 55 / 54 := by
        rw [hlog10m_eq, add_div, div_self hlog9m_pos.ne']
        have hdiv : Real.log (10 / 9) / Real.log (9 * m) ≤ (1 / 9) / 6 := by
          gcongr
        linarith
      have hsqrt_ratio :
          Real.sqrt (Real.log (10 * m)) / Real.sqrt (Real.log (9 * m)) ≤ 11 / 10 := by
        rw [← Real.sqrt_div hlog10m_pos.le]
        calc Real.sqrt (Real.log (10 * m) / Real.log (9 * m))
            ≤ Real.sqrt (55 / 54) := Real.sqrt_le_sqrt hratio
          _ ≤ 11 / 10 := by
              rw [Real.sqrt_le_iff]
              norm_num
      have hr52 : (Real.log (9 * m)) ^ (5 / 2 : ℝ) =
          (Real.log (9 * m)) ^ 2 * Real.sqrt (Real.log (9 * m)) := by
        rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hlog9m_pos,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [hr52]
      have hstep1 : -1 / Real.sqrt (Real.log (9 * m)) ≤
          (3 - (Real.log (9 * m)) ^ 2) /
            ((Real.log (9 * m)) ^ 2 * Real.sqrt (Real.log (9 * m))) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlog9m_pos)
          (mul_pos (sq_pos_of_pos hlog9m_pos) (Real.sqrt_pos.mpr hlog9m_pos))]
        nlinarith [Real.sqrt_pos.mpr hlog9m_pos]
      have hstep2 : -(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m)) ≤
          -1 / Real.sqrt (Real.log (9 * m)) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlog10m_pos) (Real.sqrt_pos.mpr hlog9m_pos)]
        have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hlog9m_pos)).mp hsqrt_ratio
        linarith
      exact hstep2.trans hstep1
    have hb2 : (3 - (Real.log (10 * m)) ^ 2) / (Real.log (10 * m)) ^ (5 / 2 : ℝ) ≤
        -(9 / 10 : ℝ) / Real.sqrt (Real.log (10 * m)) := by
      have hlog1000 : 6 < Real.log (10 * m) := hlog9m_gt6.trans hlog10m_gt
      have hr52 : (Real.log (10 * m)) ^ (5 / 2 : ℝ) =
          (Real.log (10 * m)) ^ 2 * Real.sqrt (Real.log (10 * m)) := by
        rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hlog10m_pos,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [hr52, div_le_div_iff₀
        (mul_pos (sq_pos_of_pos hlog10m_pos) (Real.sqrt_pos.mpr hlog10m_pos))
        (Real.sqrt_pos.mpr hlog10m_pos)]
      have hsq36 : 36 < (Real.log (10 * m)) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_pos.mpr hlog10m_pos]
    have hrpow_mt : (9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) ≤ (m - t) ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hm_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h910_inv : ((9 / 10 : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 6 / 5 := by
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num),
        show (6 / 5 : ℝ)⁻¹ = 5 / 6 by norm_num]
      have hsq : ((5 / 6 : ℝ) ^ 2) ≤ ((9 / 10 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((9 / 10 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg (by norm_num) _)
    have hphi_mt_neg :
        (3 - (Real.log (10 * (m - t))) ^ 2) / (Real.log (10 * (m - t))) ^ (5 / 2 : ℝ) ≤ 0 := by
      have hlog_mt : 6 < Real.log (10 * (m - t)) :=
        lt_of_lt_of_le log_nine_hundred_gt_six
          (Real.log_le_log (by norm_num) (h9m_ge.trans h10mt_ge))
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (Real.rpow_nonneg (by linarith) _)
    have h_f2_mt :
        (-(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) /
          (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) ≤
          primeAuxFSecondDeriv (m - t) := by
      rw [primeAuxFSecondDeriv_def]
      have hstepA :
          (3 - (Real.log (10 * (m - t))) ^ 2) / (Real.log (10 * (m - t))) ^ (5 / 2 : ℝ) /
            (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) ≤
          (3 - (Real.log (10 * (m - t))) ^ 2) / (Real.log (10 * (m - t))) ^ (5 / 2 : ℝ) /
            (4 * (m - t) ^ (3 / 2 : ℝ)) := by
        have hb_pos : 0 < 4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ)) :=
          mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos (by norm_num) (3 / 2 : ℝ))
            (Real.rpow_pos_of_pos hm_pos (3 / 2 : ℝ)))
        have hdiv := div_le_div_of_nonneg_left (neg_nonneg.mpr hphi_mt_neg) hb_pos
          (mul_le_mul_of_nonneg_left hrpow_mt (by norm_num))
        rw [neg_div, neg_div] at hdiv
        exact neg_le_neg_iff.mp hdiv
      have hstepB :
          (-(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) /
            (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) ≤
          (3 - (Real.log (10 * (m - t))) ^ 2) / (Real.log (10 * (m - t))) ^ (5 / 2 : ℝ) /
            (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) :=
        div_le_div_of_nonneg_right (hb1.trans hphi_le) (by positivity)
      exact (hstepB.trans hstepA).trans_eq (by rw [div_div]; ring)
    have h_f2_m :
        primeAuxFSecondDeriv m ≤
          (-(9 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) / (4 * m ^ (3 / 2 : ℝ)) := by
      rw [primeAuxFSecondDeriv_def,
        show (3 - (Real.log (10 * m)) ^ 2) /
            (4 * m ^ (3 / 2 : ℝ) * (Real.log (10 * m)) ^ (5 / 2 : ℝ)) =
          ((3 - (Real.log (10 * m)) ^ 2) / (Real.log (10 * m)) ^ (5 / 2 : ℝ)) /
            (4 * m ^ (3 / 2 : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hb2 (by positivity)
    have h_num_cmp :
        2 * ((-(9 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) / (4 * m ^ (3 / 2 : ℝ))) ≤
          (-(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) /
            (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) := by
      have hpos_base : 0 < Real.sqrt (Real.log (10 * m)) * (4 * m ^ (3 / 2 : ℝ)) :=
        mul_pos (Real.sqrt_pos.mpr hlog10m_pos)
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _))
      have hrew1 :
          2 * ((-(9 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) / (4 * m ^ (3 / 2 : ℝ))) =
            (-(9 / 5 : ℝ)) / (Real.sqrt (Real.log (10 * m)) * (4 * m ^ (3 / 2 : ℝ))) := by
        ring
      have hrew2 :
          (-(11 / 10 : ℝ) / Real.sqrt (Real.log (10 * m))) /
            (4 * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) =
          (-(11 / 10 : ℝ) * ((9 / 10 : ℝ) ^ (3 / 2 : ℝ))⁻¹) /
            (Real.sqrt (Real.log (10 * m)) * (4 * m ^ (3 / 2 : ℝ))) := by
        have h1 : Real.sqrt (Real.log (10 * m)) ≠ 0 := (Real.sqrt_pos.mpr hlog10m_pos).ne'
        have h2 : m ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        have h3 : (9 / 10 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp
      rw [hrew1, hrew2]
      refine div_le_div_of_nonneg_right ?_ hpos_base.le
      linarith
    linarith
  have hg'_mono : MonotoneOn g' (Icc 0 (m / 10)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ primeAuxFSecondDeriv (m - t) - 2 * primeAuxFSecondDeriv m)
      (convex_Icc 0 (m / 10)) ?_ ?_ ?_
    · intro t ht
      exact (hg'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc 0 (m / 10) := interior_subset ht
      exact (hg'_deriv t ht_mem).hasDerivWithinAt
    · intro t ht
      exact hg''_nonneg t (interior_subset ht)
  have hg_mono : MonotoneOn g (Icc 0 (m / 10)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 (m / 10)) ?_ ?_ ?_
    · intro t ht
      exact (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc 0 (m / 10) := interior_subset ht
      have hg'0 : g' 0 = 0 := by simp [g']
      rw [← hg'0]
      exact hg'_mono ⟨le_rfl, by linarith⟩ ht_mem ht_mem.1
  have hgx_ge : g 0 ≤ g x := hg_mono ⟨le_rfl, by linarith⟩ ⟨hx0, hxm⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  linarith


end Papers.arxiv_2606_06068
