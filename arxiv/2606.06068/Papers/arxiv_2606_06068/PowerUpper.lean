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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06068.Defs

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_06068.Estimations
import Papers.arxiv_2606_06068.PowerExpSum
import Papers.arxiv_2606_06068.Recursion
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Upper Bounds for Partitions into $d$-th Powers (Sections 3–4)

This module formalizes the inductive upper bounds for $p_d(n)$ in Sections 3 and 4 of Asaf Cohen
Antonir and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function*
(`arXiv:2606.06068v1`), together with helper identities and Section 4 errata counterexamples.

## Main declarations

- `Papers.arxiv_2606_06068.summable_power_exp`,
  `Papers.arxiv_2606_06068.power_delta_term_eq`,
  `Papers.arxiv_2606_06068.tendsto_rpow_mul_exp_neg_rpow`,
  `Papers.arxiv_2606_06068.rpow_one_div_add_one_sub_tangent`,
  `Papers.arxiv_2606_06068.rpow_one_div_add_one_sub_taylor`: shared power-partition analytic
  helpers.
- `Papers.arxiv_2606_06068.exists_powerPartitionCount_nat_le_exp`: the Section 3 inductive upper
  bound $p_d(n) \le K \exp\bigl((1 + \varepsilon) c_d n^{1/(d+1)}\bigr)$ for integer $d \ge 1$.
- `Papers.arxiv_2606_06068.exists_powerPartitionCount_le_exp`: the Section 4 inductive upper
  bound $p_d(n) \le K \exp\bigl((1 + \varepsilon) c_d n^{1/(d+1)}\bigr)$ for all real $d > 0$.
- `Papers.arxiv_2606_06068.not_powerPartitionCount_recursion_sub_one`: counterexample showing
  that the upper sum limit $(n+1)^{1/d} - 1$ written in Section 4 (line 361) omits
  $m = \lfloor (n+1)^{1/d} \rfloor$ at $(d, n) = (2, 4)$.
- `Papers.arxiv_2606_06068.not_exists_section4_gamma_at_two_half`: counterexample showing that
  the choice of $\gamma > 0$ in Section 4 (line 376) fails at $(d, \varepsilon) = (2, 1/2)$.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 3 (lines 312–326) and
  Section 4 (lines 354–388): `Papers.arxiv_2606_06068.exists_powerPartitionCount_nat_le_exp`,
  `Papers.arxiv_2606_06068.exists_powerPartitionCount_le_exp`.

## Formalization Notes

- In Section 4 (line 361), the recursion for $p_d(n)$ writes the outer upper limit as
  $(n + 1)^{1/d} - 1$. Whenever $(n + 1)^{1/d}$ is not an integer (e.g., $d = 2, n = 4$),
  this omits $m = \lfloor (n + 1)^{1/d} \rfloor$
  (`Papers.arxiv_2606_06068.not_powerPartitionCount_recursion_sub_one`).
  Using $\lfloor (n + 1)^{1/d} \rfloor$ (`Papers.arxiv_2606_06068.powerPartitionCount_recursion`)
  repairs the identity.
- In Section 4 (line 376), the proof selects $\gamma > 0$ with
  $\bigl((1 + \gamma \varepsilon)/(1 + \varepsilon)\bigr)^{1 + 1/d} \le 1 - \varepsilon$ for
  arbitrary $\varepsilon > 0$. This requires $\varepsilon$ to be sufficiently small depending on $d$
  and fails e.g. at $d = 2, \varepsilon = 1/2$
  (`Papers.arxiv_2606_06068.not_exists_section4_gamma_at_two_half`);
  our proof splits $(1 - (1 + \varepsilon)^{-(1 + 1/d)}) / 2$ instead, which works for every
  $\varepsilon > 0$.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

/-! ### Shared Analytic Helpers for Power Partitions -/

/-- Summability of $\sum_{m=0}^\infty m^d e^{-\delta m^d}$ for $d > 0$ and $\delta > 0$. -/
theorem summable_power_exp {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d)) := by
  have hlo : (fun x : ℝ ↦ x ^ ((d + 2) / d)) =o[atTop] fun x : ℝ ↦ Real.exp (δ * x) :=
    isLittleO_rpow_exp_pos_mul_atTop ((d + 2) / d) hδ
  have hcomp :=
    ((hlo.comp_tendsto (tendsto_rpow_atTop hd)).comp_tendsto tendsto_natCast_atTop_atTop).bound
      one_pos
  have h_ev : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) ≤ 1 / (m : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hcomp] with m hm hb
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp only [Function.comp_apply] at hb
    rw [← Real.rpow_mul hm_pos.le, mul_div_cancel₀ _ hd.ne',
      Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
    have hinv : Real.exp (-δ * (m : ℝ) ^ d) ≤ (m : ℝ) ^ (-(d + 2)) := by
      rw [neg_mul, Real.exp_neg, Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) hb
    calc (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d)
        ≤ (m : ℝ) ^ d * (m : ℝ) ^ (-(d + 2)) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hm_pos.le _)
      _ = (m : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
      _ = 1 / (m : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
            Real.rpow_natCast, one_div]
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  rw [← summable_nat_add_iff N]
  have hs_dom : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + N : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
      (add_left_injective N)
  refine hs_dom.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  simpa only [Function.comp_apply] using hN (m + N) (Nat.le_add_left N m)

/-- Algebraic cancellation relating $\Gamma(1 + 1/d)/(d\,\delta(k)^{1 + 1/d})$ to
$n / (\alpha^{1 + 1/d} \zeta(1 + 1/d) k^{1 + 1/d})$. -/
theorem power_delta_term_eq {d α : ℝ} (hd : 0 < d) (hα : 0 < α)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let δ : ℝ := α * powerPartitionConst d * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
    Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)) =
      (n : ℝ) / (α ^ (1 + 1 / d) * (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re) *
        ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) := by
  intro δ
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  have hΓ_pos : 0 < Real.Gamma (1 + 1 / d) := Real.Gamma_pos_of_pos (by positivity)
  have hζ_pos : 0 < (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re := zeta_one_add_inv_pos hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd1 : d + 1 ≠ 0 := by linarith
  have hnr_pow : ((n : ℝ) ^ (d / (d + 1))) ^ (1 + 1 / d) = (n : ℝ) := by
    rw [← Real.rpow_mul hn_pos.le]
    have hexp : (d / (d + 1)) * (1 + 1 / d) = 1 := by field_simp [hd.ne', hd1]
    rw [hexp, Real.rpow_one]
  have hδ_pow : δ ^ (1 + 1 / d) =
      (α ^ (1 + 1 / d) * powerPartitionConst d ^ (1 + 1 / d) * (k : ℝ) ^ (1 + 1 / d)) /
        ((d + 1) ^ (1 + 1 / d) * (n : ℝ)) := by
    dsimp only [δ]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hk_pos.le,
      Real.mul_rpow hα.le hc_pos.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), hnr_pow]
  rw [hδ_pow, powerPartitionConst_pow hd]
  let ζ : ℝ := (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re
  change Real.Gamma (1 + 1 / d) /
      (d * (α ^ (1 + 1 / d) * ((d + 1) ^ (1 + 1 / d) * (1 / d * Real.Gamma (1 + 1 / d) * ζ)) *
        (k : ℝ) ^ (1 + 1 / d) / ((d + 1) ^ (1 + 1 / d) * (n : ℝ)))) =
    (n : ℝ) / (α ^ (1 + 1 / d) * ζ) * (1 / (k : ℝ) ^ (1 + 1 / d))
  have h1 : (d + 1 : ℝ) ^ (1 + 1 / d) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h2 : α ^ (1 + 1 / d) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have h3 : (k : ℝ) ^ (1 + 1 / d) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  have h4 : Real.Gamma (1 + 1 / d) ≠ 0 := hΓ_pos.ne'
  have h5 : ζ ≠ 0 := hζ_pos.ne'
  have h6 : d ≠ 0 := hd.ne'
  have h7 : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

/-- Exponential decay of $n^a e^{-c n^b}$ as $n \to \infty$ for $b, c > 0$. -/
theorem tendsto_rpow_mul_exp_neg_rpow {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * Real.exp (-c * (n : ℝ) ^ b)) atTop (𝓝 0) := by
  have hlo : (fun x : ℝ ↦ x ^ (a / b)) =o[atTop] fun x : ℝ ↦ Real.exp (c * x) :=
    isLittleO_rpow_exp_pos_mul_atTop (a / b) hc
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (a / b) * Real.exp (-c * x)) atTop (𝓝 0) := by
    refine hlo.tendsto_div_nhds_zero.congr' ?_
    filter_upwards with x
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  refine ((h0.comp (tendsto_rpow_atTop hb)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Function.comp_apply, Function.comp_apply, ← Real.rpow_mul hn_nn, mul_div_cancel₀ _ hb.ne']

/-- First-order concavity upper bound specialized to exponent $1/(d+1)$. -/
theorem rpow_one_div_add_one_sub_tangent {d : ℝ} (hd : 0 < d) {n x : ℝ} (hn : 0 < n)
    (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    (n - x) ^ (1 / (d + 1)) ≤ n ^ (1 / (d + 1)) - x / ((d + 1) * n ^ (d / (d + 1))) := by
  have h1 : 0 < (1 : ℝ) / (d + 1) := by positivity
  have h2 : (1 : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have ht := rpow_sub_le_tangent h1 h2 hn hx0 hxn
  have hd1 : d + 1 ≠ 0 := by linarith
  have hexp : (1 : ℝ) / (d + 1) - 1 = -(d / (d + 1)) := by field_simp; ring
  rw [hexp, Real.rpow_neg hn.le] at ht
  refine ht.trans_eq ?_
  field_simp

/-- Second-order Taylor lower bound specialized to exponent $1/(d+1)$. -/
theorem rpow_one_div_add_one_sub_taylor {d : ℝ} (hd : 0 < d) {n x : ℝ} (hn : 0 < n)
    (hx0 : 0 ≤ x) (hxn : x ≤ n / 2) :
    n ^ (1 / (d + 1)) - x / ((d + 1) * n ^ (d / (d + 1))) -
        (2 * d / (d + 1) ^ 2) * n ^ (1 / (d + 1) - 2) * x ^ 2 ≤
      (n - x) ^ (1 / (d + 1)) := by
  have h1 : 0 < (1 : ℝ) / (d + 1) := by positivity
  have h2 : (1 : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have ht := rpow_sub_ge_taylor h1 h2 hn hx0 hxn
  have hd1 : d + 1 ≠ 0 := by linarith
  have hexp : (1 : ℝ) / (d + 1) - 1 = -(d / (d + 1)) := by field_simp; ring
  have hcoeff : 2 * ((1 : ℝ) / (d + 1)) * (1 - 1 / (d + 1)) = 2 * d / (d + 1) ^ 2 := by
    field_simp; ring
  rw [hexp, Real.rpow_neg hn.le, hcoeff] at ht
  refine le_trans (le_of_eq ?_) ht
  field_simp

private lemma tendsto_rpow_neg_mul_one_add_log {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-r) * (1 + Real.log (n : ℝ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-r) * (1 + Real.log x)) atTop (𝓝 0) := by
    have hlog := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
    have hpow := tendsto_rpow_neg_atTop hr
    have hsum := hpow.add hlog
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, mul_add, mul_one, inv_mul_eq_div]
  exact h0.comp tendsto_natCast_atTop_atTop

private lemma tendsto_power_delta_scaled {d α b : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ α * powerPartitionConst d * (Real.log (n : ℝ)) ^ b /
      ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ (Real.log x) ^ b / x ^ (d / (d + 1))) atTop (𝓝 0) := by
    by_cases hb : b ≤ 0
    · have hr : Tendsto (fun x : ℝ ↦ x ^ (-(d / (d + 1)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
      · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0,
          eventually_gt_atTop 0] with x hlog hx
        exact div_nonneg (Real.rpow_nonneg hlog _) (Real.rpow_nonneg hx.le _)
      · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
          eventually_gt_atTop 0] with x hx1 hx0
        rw [Real.rpow_neg hx0.le, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hx1 hb)
    · push Not at hb
      exact (isLittleO_log_rpow_rpow_atTop b
        (by positivity : 0 < d / (d + 1))).tendsto_div_nhds_zero
  have h0 := (hdiv.comp tendsto_natCast_atTop_atTop).const_mul (α * powerPartitionConst d / (d + 1))
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards with n
  dsimp only [Function.comp_apply]
  have hd1 : d + 1 ≠ 0 := by linarith
  field_simp

/-! ### Section 3: Upper Bound for Positive-Integer Powers -/

private lemma power_nat_upper_step_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
        (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
          Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
            (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) * (m : ℝ) ^ d) ≤
        (n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let c : ℝ := powerPartitionConst d
  let α : ℝ := 1 + ε
  have hc_pos : 0 < c := powerPartitionConst_pos hd_pos
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_pow_gt1 : 1 < α ^ (1 + 1 / (d : ℝ)) :=
    Real.one_lt_rpow (by dsimp [α]; linarith) (by positivity)
  let γ : ℝ := 1 - 1 / α ^ (1 + 1 / (d : ℝ))
  have hγ_pos : 0 < γ := sub_pos.mpr ((div_lt_one (by positivity)).mpr hα_pow_gt1)
  let C₂ : ℝ := 2 * ((d : ℝ) + 1) / (Real.exp 1 * α * c)
  have hlim : Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-(1 / ((d : ℝ) + 1))) *
      (1 + Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_mul_one_add_log
      (by positivity : (0 : ℝ) < 1 / ((d : ℝ) + 1))).const_mul C₂
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by ring
  have h_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
        (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
          Real.exp (-(α * c * (k : ℝ) /
            (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) * (m : ℝ) ^ d) ≤
        (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iic_mem_nhds hγ_pos)] with n hn hsm
    refine ⟨hn, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let M : ℕ := Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))
    let δ : ℕ → ℝ := fun k ↦
      α * c * (k : ℝ) / (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))
    have h_swap :
        (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ d *
            ∑ k ∈ Finset.Icc 1 (n / m ^ d), Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤
          ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 M,
            (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ)) := by
      have h1 :
          (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ d *
              ∑ k ∈ Finset.Icc 1 (n / m ^ d), Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤
            ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 n,
              (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]
        simp_rw [← Real.rpow_natCast (m : ℝ) d]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (Nat.div_le_self _ _)⟩)
          (fun _ _ _ ↦ by positivity)
      exact h1.trans_eq Finset.sum_comm
    let ζ : ℝ := (riemannZeta ((1 + 1 / (d : ℝ) : ℝ) : ℂ)).re
    have hζ_pos : 0 < ζ := zeta_one_add_inv_pos hd_pos
    have h_per_k : ∀ k ∈ Finset.Icc 1 n,
        (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ))) ≤
          ((n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ)) *
            ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / (d : ℝ))) +
            C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have hδk : 0 < δ k := by dsimp [δ]; positivity
      have hsum_le :
          (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ))) ≤
            ∑' m : ℕ, (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ)) :=
        (summable_power_exp hd_pos hδk).sum_le_tsum (Finset.Icc 1 M) fun m _ ↦
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
      have h_tsum := tsum_power_exp_le hd_pos hδk
      have h_eq1 := power_delta_term_eq hd_pos hα_pos hn hk.1
      have h_eq2 : 2 / (Real.exp 1 * δ k) =
          C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ)) := by
        dsimp only [C₂, δ]
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hnr_ne : (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≠ 0 :=
          (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hα_pos.ne', hc_pos.ne', hk_pos.ne']
      rw [h_eq1, h_eq2] at h_tsum
      exact hsum_le.trans h_tsum
    have h_first :
        (∑ k ∈ Finset.Icc 1 n,
            ((n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ)) *
              ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤
          (1 - γ) * (n : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (sum_Icc_inv_rpow_le_zeta hd_pos n)
        (by positivity : 0 ≤ (n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ))
      refine h1.trans_eq ?_
      change ((n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ)) * ζ = (1 - γ) * (n : ℝ)
      dsimp only [γ]
      have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
      have hα_ne : α ^ (1 + 1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      field_simp
      ring
    have h_second :
        (∑ k ∈ Finset.Icc 1 n,
            C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ))) ≤
          γ * (n : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (Real.sum_Icc_one_div_le_one_add_log hn)
        (by positivity : 0 ≤ C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))
      have hsplit : (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) =
          (n : ℝ) ^ (-(1 / ((d : ℝ) + 1))) * (n : ℝ) := by
        conv_lhs =>
          rw [show (d : ℝ) / ((d : ℝ) + 1) = -(1 / ((d : ℝ) + 1)) + 1 by
            have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring,
            Real.rpow_add hn_pos, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right (mem_Iic.mp hsm) hn_pos.le
      refine h1.trans (le_trans (le_of_eq ?_) hmul)
      rw [hsplit]
      ring
    calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ d *
            ∑ k ∈ Finset.Icc 1 (n / m ^ d), Real.exp (-(δ k) * (m : ℝ) ^ d)
        ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 M,
            (m : ℝ) ^ (d : ℝ) * Real.exp (-(δ k) * (m : ℝ) ^ (d : ℝ)) := h_swap
      _ ≤ ∑ k ∈ Finset.Icc 1 n,
            (((n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ)) *
              ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / (d : ℝ))) +
              C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ))) :=
          Finset.sum_le_sum h_per_k
      _ = (∑ k ∈ Finset.Icc 1 n,
              ((n : ℝ) / (α ^ (1 + 1 / (d : ℝ)) * ζ)) *
                ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / (d : ℝ)))) +
            (∑ k ∈ Finset.Icc 1 n,
              C₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ))) :=
          Finset.sum_add_distrib
      _ ≤ (1 - γ) * (n : ℝ) + γ * (n : ℝ) := add_le_add h_first h_second
      _ = (n : ℝ) := by ring
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  exact ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ (hn₀ n hn).2⟩

/-- **Inductive upper bound for integer power partitions** (Section 3, lines 312–326):
for every integer $d \ge 1$ and $\varepsilon > 0$, there exists $K > 0$ such that for all
$n \in \mathbb{N}$, $p_d(n) \le K \exp\bigl((1 + \varepsilon) c_d n^{1/(d+1)}\bigr)$. -/
theorem exists_powerPartitionCount_nat_le_exp {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (powerPartitionCount (d : ℝ) (by positivity) n : ℝ) ≤
        K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd_pos
  obtain ⟨n₀, _, hstep⟩ := power_nat_upper_step_bound hd hε
  let K : ℝ := 1 + ∑ i ∈ Finset.range (n₀ + 1), (powerPartitionCount (d : ℝ) hd_pos i : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn_le : n ≤ n₀
    · have hmem : n ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum (f := fun i ↦ (powerPartitionCount (d : ℝ) hd_pos i : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hmem
      have hexp_ge1 : 1 ≤ Real.exp ((1 + ε) * powerPartitionConst d *
          (n : ℝ) ^ (1 / ((d : ℝ) + 1))) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (mul_nonneg (by linarith) hc_pos.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (by linarith only [h1] : (powerPartitionCount (d : ℝ) hd_pos n : ℝ) ≤ K).trans
        (le_mul_of_one_le_right hK_pos.le hexp_ge1)
    · push Not at hn_le
      have hn_pos : 0 < n := by omega
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hrec : (n : ℝ) * (powerPartitionCount (d : ℝ) hd_pos n : ℝ) =
          ∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
            (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
              (powerPartitionCount (d : ℝ) hd_pos (n - m ^ d * k) : ℝ) := by
        exact_mod_cast powerPartitionCount_nat_recursion hd n
      have h_ih_sum :
          (∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
              (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
                (powerPartitionCount (d : ℝ) hd_pos (n - m ^ d * k) : ℝ)) ≤
            K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) *
              ∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
                (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
                  Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                    (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) * (m : ℝ) ^ d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hm_pos : 0 < m := hm.1
        have h_in :
            (∑ k ∈ Finset.Icc 1 (n / m ^ d),
                (powerPartitionCount (d : ℝ) hd_pos (n - m ^ d * k) : ℝ)) ≤
              K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) *
                ∑ k ∈ Finset.Icc 1 (n / m ^ d),
                  Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                    (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) * (m : ℝ) ^ d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hmk_pos : 0 < m ^ d * k := Nat.mul_pos (Nat.pow_pos hm_pos) hk.1
          have hmk_le : m ^ d * k ≤ n :=
            (Nat.mul_le_mul_left (m ^ d) hk.2).trans (Nat.mul_div_le n (m ^ d))
          have h_ih := ih (n - m ^ d * k) (Nat.sub_lt hn_pos hmk_pos)
          have htang := rpow_one_div_add_one_sub_tangent hd_pos hn_real_pos
            (Nat.cast_nonneg _) (by exact_mod_cast hmk_le)
          have hexp_le :
              Real.exp ((1 + ε) * powerPartitionConst d *
                  ((n - m ^ d * k : ℕ) : ℝ) ^ (1 / ((d : ℝ) + 1))) ≤
                Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) *
                  Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                    (((d : ℝ) + 1) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) * (m : ℝ) ^ d) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [Nat.cast_sub hmk_le]
            have hmul := mul_le_mul_of_nonneg_left htang
              (by positivity : 0 ≤ (1 + ε) * powerPartitionConst d)
            refine hmul.trans_eq ?_
            push_cast
            ring
          exact h_ih.trans ((mul_le_mul_of_nonneg_left hexp_le hK_pos.le).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left h_in (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq
          (by ring)
      have h_final : (n : ℝ) * (powerPartitionCount (d : ℝ) hd_pos n : ℝ) ≤
          (n : ℝ) * (K * Real.exp ((1 + ε) * powerPartitionConst d *
            (n : ℝ) ^ (1 / ((d : ℝ) + 1)))) := by
        have h1 : (n : ℝ) * (powerPartitionCount (d : ℝ) hd_pos n : ℝ) ≤
            K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) *
              (n : ℝ) :=
          (hrec.symm ▸ h_ih_sum).trans
            (mul_le_mul_of_nonneg_left (hstep n hn_le.le) (by positivity))
        exact h1.trans_eq (mul_comm _ _)
      exact le_of_mul_le_mul_left h_final hn_real_pos

/-! ### Section 4: Upper Bound for General Real Powers $d > 0$ -/

private lemma power_upper_A_bound {d ε ξ τ δ₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hξ : 0 < ξ)
    (h_tau : (1 + ξ) ^ 2 / (1 + ε) ^ (1 + 1 / d) ≤ 1 - τ)
    (hδ₀ : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-δ * (m : ℝ) ^ d) ≤
        (1 + ξ) * Real.Gamma (1 + 1 / d) / (d * δ ^ (1 + 1 / d)))
    {n M N : ℕ} (hn : 0 < n)
    (hδ_max : (1 + ε) * powerPartitionConst d * (M : ℝ) /
      ((d + 1) * (n : ℝ) ^ (d / (d + 1))) < δ₀)
    (hexp_max : Real.exp ((1 + ε) * powerPartitionConst d * (M : ℝ) /
      ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) ≤ 1 + ξ) :
    (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d *
        Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
          ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
      (1 - τ) * (n : ℝ) := by
  let α : ℝ := 1 + ε
  let c : ℝ := powerPartitionConst d
  let δ : ℕ → ℝ := fun k ↦ α * c * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
  let ζ : ℝ := (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re
  have hc_pos : 0 < c := powerPartitionConst_pos hd
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hζ_pos : 0 < ζ := zeta_one_add_inv_pos hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
        ((1 + ξ) ^ 2 / (α ^ (1 + 1 / d) * ζ)) * (n : ℝ) *
          ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hδk_pos : 0 < δ k := by dsimp [δ]; positivity
    have hδk_le : δ k ≤ δ M := by dsimp [δ]; gcongr; exact hk.2
    have h_m_le : ∀ m ∈ Finset.Icc 2 N,
        (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
          (1 + ξ) * ((m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) := by
      intro m _
      have hfl : (m : ℝ) ^ d - 1 ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((m : ℝ) ^ d)]
      have hexp_split :
          Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
            Real.exp (δ k) * Real.exp (-(δ k) * (m : ℝ) ^ d) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left hfl hδk_pos.le
        linarith
      have hexp_le : Real.exp (δ k) ≤ 1 + ξ :=
        (Real.exp_le_exp.mpr hδk_le).trans hexp_max
      have h2 := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-(δ k) * (m : ℝ) ^ d)).le
      exact (mul_le_mul_of_nonneg_left (hexp_split.trans h2)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)
    have hsum1 :
        (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
          (1 + ξ) * ∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) :=
      (Finset.sum_le_sum h_m_le).trans_eq (Finset.mul_sum _ _ _).symm
    have hsum2 :
        (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d)) ≤
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(δ k) * (m : ℝ) ^ d) :=
      (summable_power_exp hd hδk_pos).sum_le_tsum (Finset.Icc 2 N) fun m _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
    have h_tsum := hδ₀ (δ k) hδk_pos (hδk_le.trans_lt hδ_max)
    rw [mul_div_assoc, power_delta_term_eq hd hα_pos hn hk.1] at h_tsum
    refine (hsum1.trans
      (mul_le_mul_of_nonneg_left (hsum2.trans h_tsum) (by positivity))).trans_eq ?_
    change (1 + ξ) * ((1 + ξ) * ((n : ℝ) / (α ^ (1 + 1 / d) * ζ) *
        (1 / (k : ℝ) ^ (1 + 1 / d)))) =
      (1 + ξ) ^ 2 / (α ^ (1 + 1 / d) * ζ) * (n : ℝ) * (1 / (k : ℝ) ^ (1 + 1 / d))
    ring
  calc (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 2 N,
          (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 M,
          ((1 + ξ) ^ 2 / (α ^ (1 + 1 / d) * ζ)) * (n : ℝ) *
            ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) := Finset.sum_le_sum h_per_k
    _ = ((1 + ξ) ^ 2 / (α ^ (1 + 1 / d) * ζ)) * (n : ℝ) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d) := by rw [Finset.mul_sum]
    _ ≤ ((1 + ξ) ^ 2 / (α ^ (1 + 1 / d) * ζ)) * (n : ℝ) * ζ :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_rpow_le_zeta hd M) (by positivity)
    _ = ((1 + ξ) ^ 2 / α ^ (1 + 1 / d)) * (n : ℝ) := by
        have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
        field_simp
    _ ≤ (1 - τ) * (n : ℝ) := mul_le_mul_of_nonneg_right h_tau hn_pos.le

private lemma power_upper_B_bound {d ε τ : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {n M N : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (h_tail_bd : (1 / ((1 - (2 : ℝ) ^ (-d)) * (1 + ε)) ^ (1 + 1 / d)) *
        ((M : ℝ) ^ (-(1 / d)) / (1 / d)) ≤ τ / 3)
    (h_log_bd : (2 * (d + 1) / (Real.exp 1 * (1 - (2 : ℝ) ^ (-d)) * (1 + ε) *
        powerPartitionConst d)) * (n : ℝ) ^ (-(1 / (d + 1))) * (1 + Real.log (n : ℝ)) ≤ τ / 3) :
    (∑ k ∈ Finset.Icc (M + 1) n, ∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d *
        Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
          ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
      (2 * τ / 3) * (n : ℝ) := by
  let α : ℝ := 1 + ε
  let η : ℝ := 1 - (2 : ℝ) ^ (-d)
  let ζ : ℝ := (riemannZeta ((1 + 1 / d : ℝ) : ℂ)).re
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have h2d_lt1 : (2 : ℝ) ^ (-d) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hd)
  have hη_pos : 0 < η := sub_pos.mpr h2d_lt1
  have hζ_pos : 0 < ζ := zeta_one_add_inv_pos hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let δ : ℕ → ℝ := fun k ↦
    α * powerPartitionConst d * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
  let C₁ : ℝ := 1 / ((η * α) ^ (1 + 1 / d) * ζ)
  let C₂ : ℝ := 2 * (d + 1) / (Real.exp 1 * η * α * powerPartitionConst d)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity [hζ_pos]
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity [hc_pos]
  have h_per_k : ∀ k ∈ Finset.Icc (M + 1) n,
      (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
        C₁ * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) +
          C₂ * (n : ℝ) ^ (d / (d + 1)) * ((1 : ℝ) / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hηδk_pos : 0 < η * δ k := by dsimp [δ]; positivity
    have h_m_le : ∀ m ∈ Finset.Icc 2 N,
        (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
          (m : ℝ) ^ d * Real.exp (-(η * δ k) * (m : ℝ) ^ d) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      have hdiv2 : (1 : ℝ) ≤ (m : ℝ) / 2 := by linarith
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-d) * (m : ℝ) ^ d := by
        have h1 : (1 : ℝ) ≤ ((m : ℝ) / 2) ^ d := Real.one_le_rpow hdiv2 hd.le
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm] at h1
        exact h1
      have hfl : η * (m : ℝ) ^ d ≤ (Nat.floor ((m : ℝ) ^ d) : ℝ) := by
        have hlt := (Nat.lt_floor_add_one ((m : ℝ) ^ d)).le
        have hsub : η * (m : ℝ) ^ d = (m : ℝ) ^ d - (2 : ℝ) ^ (-d) * (m : ℝ) ^ d := by
          dsimp [η]; ring
        linarith
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hδk_nn : 0 ≤ δ k := by dsimp [δ]; positivity
      have h1 := mul_le_mul_of_nonneg_left hfl hδk_nn
      linarith
    have hsum1 :
        (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(η * δ k) * (m : ℝ) ^ d) :=
      (Finset.sum_le_sum h_m_le).trans
        ((summable_power_exp hd hηδk_pos).sum_le_tsum (Finset.Icc 2 N) fun m _ ↦
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
    have h_tsum := tsum_power_exp_le hd hηδk_pos
    have hηδk_eq : η * δ k =
        (η * α) * powerPartitionConst d * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
      dsimp [δ]; ring
    have hsum1' :
        (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
          ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-((η * α) * powerPartitionConst d * (k : ℝ) /
            ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (m : ℝ) ^ d) := by
      rwa [← hηδk_eq]
    rw [hηδk_eq, power_delta_term_eq hd (mul_pos hη_pos hα_pos) hn (by omega)] at h_tsum
    have h2_eq : 2 / (Real.exp 1 * ((η * α) * powerPartitionConst d * (k : ℝ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1))))) =
        C₂ * (n : ℝ) ^ (d / (d + 1)) * ((1 : ℝ) / (k : ℝ)) := by
      dsimp only [C₂]
      have hd1 : d + 1 ≠ 0 := by linarith
      have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hnr_ne : (n : ℝ) ^ (d / (d + 1)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hη_pos.ne', hα_pos.ne', hc_pos.ne', hk_pos.ne']
    rw [h2_eq] at h_tsum
    refine (hsum1'.trans h_tsum).trans_eq ?_
    change (n : ℝ) / ((η * α) ^ (1 + 1 / d) * ζ) * (1 / (k : ℝ) ^ (1 + 1 / d)) +
        C₂ * (n : ℝ) ^ (d / (d + 1)) * (1 / (k : ℝ)) =
      C₁ * (n : ℝ) * (1 / (k : ℝ) ^ (1 + 1 / d)) +
        C₂ * (n : ℝ) ^ (d / (d + 1)) * (1 / (k : ℝ))
    dsimp only [C₁]
    ring
  have h_sum_rpow :
      (∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) ≤
        (M : ℝ) ^ (-(1 / d)) / (1 / d) := by
    by_cases hMn : n < M + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · push Not at hMn
      have hs := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re
        (by linarith [one_div_pos.mpr hd] : 1 < 1 + 1 / d)
      have hs' : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j + (M + 1) : ℕ) : ℝ) ^ (1 + 1 / d)) := by
        have hs_nat : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 + 1 / d)) := by
          refine hs.summable.congr fun j ↦ ?_
          rw [Real.rpow_neg (by positivity), one_div]
          push_cast; rw [one_div]
        exact (hs_nat.comp_injective (add_left_injective M)).congr fun j ↦ by
          have hadd : j + M + 1 = j + (M + 1) := by omega
          rw [Function.comp_apply, hadd]
      have h_eq : (∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) =
          ∑ j ∈ Finset.range (n - M), (1 : ℝ) / ((j + (M + 1) : ℕ) : ℝ) ^ (1 + 1 / d) := by
        refine Finset.sum_nbij' (fun k ↦ k - (M + 1)) (fun j ↦ j + (M + 1))
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [show (k : ℝ) = ((k - (M + 1) + (M + 1) : ℕ) : ℝ) by
          exact_mod_cast (by omega : k = k - (M + 1) + (M + 1))]
      have h_tail := tsum_Ici_inv_rpow_le (by linarith [one_div_pos.mpr hd] : 1 < 1 + 1 / d)
        (M + 1) (by omega)
      rw [show ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) by push_cast; ring,
        show 1 - (1 + 1 / d) = -(1 / d) by ring,
        show 1 + 1 / d - 1 = 1 / d by ring] at h_tail
      exact h_eq ▸ (hs'.sum_le_tsum (Finset.range (n - M)) fun _ _ ↦ by positivity).trans h_tail
  have h_sum_inv :
      (∑ k ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    have hsub : Finset.Icc (M + 1) n ⊆ Finset.Icc 1 n := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by omega, hk.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Real.sum_Icc_one_div_le_one_add_log hn)
  have h_part1 :
      (∑ k ∈ Finset.Icc (M + 1) n, C₁ * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d))) ≤
        (τ / 3) * (n : ℝ) := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left h_sum_rpow (mul_nonneg hC₁_nn hn_pos.le)
    have h_coeff : C₁ * ((M : ℝ) ^ (-(1 / d)) / (1 / d)) ≤ τ / 3 := by
      have hζ1 : 1 ≤ ζ := by
        simpa [ζ] using le_hasSum (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re
          (by linarith [one_div_pos.mpr hd] : 1 < 1 + 1 / d)) 0 fun _ _ ↦ by positivity
      have hC₁_le : C₁ ≤ 1 / (η * α) ^ (1 + 1 / d) := by
        dsimp only [C₁]
        exact div_le_div_of_nonneg_left zero_le_one
          (Real.rpow_pos_of_pos (mul_pos hη_pos hα_pos) _)
          (le_mul_of_one_le_right (Real.rpow_nonneg (mul_pos hη_pos hα_pos).le _) hζ1)
      exact (mul_le_mul_of_nonneg_right hC₁_le (by positivity)).trans h_tail_bd
    exact h1.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h_coeff hn_pos.le))
  have h_part2 :
      (∑ k ∈ Finset.Icc (M + 1) n, C₂ * (n : ℝ) ^ (d / (d + 1)) * ((1 : ℝ) / (k : ℝ))) ≤
        (τ / 3) * (n : ℝ) := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left h_sum_inv
      (by positivity : 0 ≤ C₂ * (n : ℝ) ^ (d / (d + 1)))
    have hsplit : (n : ℝ) ^ (d / (d + 1)) = (n : ℝ) ^ (-(1 / (d + 1))) * (n : ℝ) := by
      conv_lhs =>
        rw [show d / (d + 1) = -(1 / (d + 1)) + 1 by
          have hd1 : d + 1 ≠ 0 := by linarith
          field_simp; ring,
          Real.rpow_add hn_pos, Real.rpow_one]
    refine h1.trans ?_
    rw [hsplit]
    calc C₂ * ((n : ℝ) ^ (-(1 / (d + 1))) * (n : ℝ)) * (1 + Real.log (n : ℝ))
        = (C₂ * (n : ℝ) ^ (-(1 / (d + 1))) * (1 + Real.log (n : ℝ))) * (n : ℝ) := by ring
      _ ≤ (τ / 3) * (n : ℝ) := mul_le_mul_of_nonneg_right h_log_bd hn_pos.le
  calc (∑ k ∈ Finset.Icc (M + 1) n, ∑ m ∈ Finset.Icc 2 N,
          (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)))
      ≤ ∑ k ∈ Finset.Icc (M + 1) n,
          (C₁ * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d)) +
            C₂ * (n : ℝ) ^ (d / (d + 1)) * ((1 : ℝ) / (k : ℝ))) :=
        Finset.sum_le_sum h_per_k
    _ = (∑ k ∈ Finset.Icc (M + 1) n, C₁ * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ (1 + 1 / d))) +
          (∑ k ∈ Finset.Icc (M + 1) n, C₂ * (n : ℝ) ^ (d / (d + 1)) * ((1 : ℝ) / (k : ℝ))) :=
        Finset.sum_add_distrib
    _ ≤ (τ / 3) * (n : ℝ) + (τ / 3) * (n : ℝ) := add_le_add h_part1 h_part2
    _ = (2 * τ / 3) * (n : ℝ) := by ring

private lemma power_upper_step_bound {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
        (Nat.floor ((m : ℝ) ^ d) : ℝ) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
              ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
        (n : ℝ) := by
  let α : ℝ := 1 + ε
  let c : ℝ := powerPartitionConst d
  let η : ℝ := 1 - (2 : ℝ) ^ (-d)
  have hc_pos : 0 < c := powerPartitionConst_pos hd
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_pow_gt1 : 1 < α ^ (1 + 1 / d) := Real.one_lt_rpow (by dsimp [α]; linarith) (by positivity)
  let τ : ℝ := (1 - α ^ (-(1 + 1 / d))) / 2
  have hτ_pos : 0 < τ := by
    dsimp only [τ]
    rw [Real.rpow_neg hα_pos.le, ← one_div]
    linarith [(div_lt_one (by positivity)).mpr hα_pow_gt1]
  have h2tau : α ^ (-(1 + 1 / d)) = 1 - 2 * τ := by dsimp only [τ]; ring
  have h1_tau_gt : 1 / α ^ (1 + 1 / d) < 1 - τ := by
    rw [one_div, ← Real.rpow_neg hα_pos.le, h2tau]
    linarith
  have h_prod_gt1 : 1 < (1 - τ) * α ^ (1 + 1 / d) :=
    (div_lt_iff₀ (by positivity)).mp h1_tau_gt
  let ξ : ℝ := Real.sqrt ((1 - τ) * α ^ (1 + 1 / d)) - 1
  have hξ_pos : 0 < ξ := by
    dsimp [ξ]
    rw [sub_pos, Real.lt_sqrt zero_le_one]
    linarith only [h_prod_gt1]
  have hξ_tau : (1 + ξ) ^ 2 / α ^ (1 + 1 / d) ≤ 1 - τ := by
    have h1 : 1 + ξ = Real.sqrt ((1 - τ) * α ^ (1 + 1 / d)) := by dsimp [ξ]; ring
    rw [h1, Real.sq_sqrt (by linarith only [h_prod_gt1]),
      mul_div_cancel_right₀ _ (by positivity : (0 : ℝ) < α ^ (1 + 1 / d)).ne']
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_tsum_power_exp_le hd hξ_pos
  have h_eta_pos : 0 < η := by
    dsimp [η]; rw [Real.rpow_neg zero_le_two]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hd))
  have h_delta_M_lim := tendsto_power_delta_scaled (α := α) (b := 2) hd
  have h_delta_1_lim := tendsto_power_delta_scaled (α := α) (b := 0) hd
  have h_log_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_M_atTop : Tendsto (fun n : ℕ ↦ Nat.floor ((Real.log (n : ℝ)) ^ 2)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp h_log_atTop)
  have h_tail_lim :
      Tendsto (fun n : ℕ ↦
        (1 / (η * α) ^ (1 + 1 / d)) *
          ((Nat.floor ((Real.log (n : ℝ)) ^ 2) : ℝ) ^ (-(1 / d)) / (1 / d))) atTop (𝓝 0) := by
    have h0 := (((tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp
      (tendsto_natCast_atTop_atTop.comp h_M_atTop)).div_const (1 / d)).const_mul
      (1 / (η * α) ^ (1 + 1 / d))
    rw [zero_div, mul_zero] at h0
    exact h0.congr fun n ↦ rfl
  let C₂ : ℝ := 2 * (d + 1) / (Real.exp 1 * η * α * c)
  have h_log_lim :
      Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-(1 / (d + 1))) * (1 + Real.log (n : ℝ)))
        atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_mul_one_add_log (by positivity : 0 < 1 / (d + 1))).const_mul C₂
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by ring
  have h_m1_lim :
      Tendsto (fun n : ℕ ↦
        (2 * (d + 1) / (α * c)) * (n : ℝ) ^ (-(1 / (d + 1)))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (d + 1))).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * (d + 1) / (α * c))
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ rfl
  have h_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
        (Nat.floor ((m : ℝ) ^ d) : ℝ) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            Real.exp (-(α * c * (k : ℝ) /
              ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
        (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10, h_M_atTop.eventually_ge_atTop 1,
      h_delta_M_lim.eventually (Iio_mem_nhds hδ₀_pos),
      h_delta_M_lim.eventually (Iic_mem_nhds (Real.log_pos (by linarith : 1 < 1 + ξ))),
      h_delta_1_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h_tail_lim.eventually (Iic_mem_nhds (by positivity : 0 < τ / 3)),
      h_log_lim.eventually (Iic_mem_nhds (by positivity : 0 < τ / 3)),
      h_m1_lim.eventually (Iic_mem_nhds (by positivity : 0 < τ / 3))]
      with n hn10 hM1 hδM_lt hδM_exp hδ1_half h_tail_bd h_log_bd h_m1_bd
    refine ⟨by omega, ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let N : ℕ := Nat.floor ((n + 1 : ℝ) ^ (1 / d))
    let M : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 2)
    have hN1 : 1 ≤ N := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by linarith [hn_pos]) (by positivity)
    let δ : ℕ → ℝ := fun k ↦ α * c * (k : ℝ) / ((d + 1) * (n : ℝ) ^ (d / (d + 1)))
    have hδM_le_lim : δ M ≤ α * powerPartitionConst d * (Real.log (n : ℝ)) ^ (2 : ℝ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
      have hM_le : (M : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Nat.floor_le (sq_nonneg _)
      dsimp [δ, c]; gcongr
    have hδ1_eq : δ 1 = α * c * (Real.log (n : ℝ)) ^ (0 : ℝ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1))) := by
      dsimp [δ]; simp
    have h_fl_le : ∀ m ∈ Finset.Icc 1 N,
        (Nat.floor ((m : ℝ) ^ d) : ℝ) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
          (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 n,
            Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
      intro m _
      have h1 : (Nat.floor ((m : ℝ) ^ d) : ℝ) ≤ (m : ℝ) ^ d := Nat.floor_le (by positivity)
      have h2 : ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) ≤
          ∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (Nat.div_le_self _ _)⟩)
          (fun _ _ _ ↦ (Real.exp_pos _).le)
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)
    have h_m_split :
        (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ d *
            ∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) =
          (∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k))) +
            ∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d *
              ∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
      have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hIco2 : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
        ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, hIco2, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ N + 1)]
      have h12 : Finset.Ico 1 2 = {1} := by
        ext; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [h12, Finset.sum_singleton]
      simp
    have h_swap_split :
        (∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ d *
            ∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) ≤
          (∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 2 N,
              (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ))) +
            ∑ k ∈ Finset.Icc (M + 1) n, ∑ m ∈ Finset.Icc 2 N,
              (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
      have h_mul : ∀ m ∈ Finset.Icc 2 N,
          (m : ℝ) ^ d * ∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) =
            ∑ k ∈ Finset.Icc 1 n,
              (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) :=
        fun _ _ ↦ Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl h_mul, Finset.sum_comm]
      by_cases hMn : M ≤ n
      · have h1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
          ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have h2 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
          ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have h3 : Finset.Icc (M + 1) n = Finset.Ico (M + 1) (n + 1) := by
          ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [h1, h2, h3,
          ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ n + 1)]
      · push Not at hMn
        have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 M := fun k hk ↦ by
          rw [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (by omega)⟩
        have h_nonneg : ∀ k : ℕ, 0 ≤ ∑ m ∈ Finset.Icc 2 N,
            (m : ℝ) ^ d * Real.exp (-(δ k) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) :=
          fun _ ↦ Finset.sum_nonneg fun m _ ↦
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) d) (Real.exp_pos _).le
        have h_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ h_nonneg k)
        exact h_le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ h_nonneg k))
    have h_m1_sum : (∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k))) ≤ (τ / 3) * (n : ℝ) := by
      have hδ1_pos : 0 < δ 1 := by dsimp [δ]; positivity
      have hδ1_le : δ 1 ≤ 1 / 2 := hδ1_eq ▸ mem_Iic.mp hδ1_half
      have h_rew : (∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k))) =
          ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(δ 1))) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [δ]
        ring
      have hexp_lt1 : Real.exp (-(δ 1)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ1_pos)
      have h_geom := (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1).sum_le_tsum
        (Finset.Icc 1 n) fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
      rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1] at h_geom
      have h1e_ge : δ 1 / 2 ≤ 1 - Real.exp (-(δ 1)) := by
        have hgt := one_sub_exp_neg_gt_sub_sq hδ1_pos (hδ1_le.trans_lt (by norm_num))
        have hsq : (δ 1) ^ 2 ≤ δ 1 / 2 := by nlinarith only [hδ1_pos, hδ1_le]
        linarith only [hgt, hsq]
      have hinv : (1 - Real.exp (-(δ 1)))⁻¹ ≤ 2 / δ 1 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hexp_lt1) hδ1_pos]
        linarith only [h1e_ge]
      have h_step : 2 / δ 1 = (2 * (d + 1) / (α * c)) * (n : ℝ) ^ (-(1 / (d + 1))) * (n : ℝ) := by
        dsimp [δ]
        have hsplit : (n : ℝ) ^ (d / (d + 1)) = (n : ℝ) ^ (-(1 / (d + 1))) * (n : ℝ) := by
          conv_lhs =>
            rw [show d / (d + 1) = -(1 / (d + 1)) + 1 by
              have hd1 : d + 1 ≠ 0 := by linarith
              field_simp; ring,
              Real.rpow_add hn_pos, Real.rpow_one]
        have hnr_ne : (n : ℝ) ^ (-(1 / (d + 1))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hd1 : d + 1 ≠ 0 := by linarith
        rw [hsplit]
        field_simp [hα_pos.ne', hc_pos.ne']
        ring
      calc (∑ k ∈ Finset.Icc 1 n, Real.exp (-(δ k)))
          = ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(δ 1))) ^ k := h_rew
        _ ≤ (1 - Real.exp (-(δ 1)))⁻¹ := h_geom
        _ ≤ 2 / δ 1 := hinv
        _ = ((2 * (d + 1) / (α * c)) * (n : ℝ) ^ (-(1 / (d + 1)))) * (n : ℝ) := h_step
        _ ≤ (τ / 3) * (n : ℝ) := mul_le_mul_of_nonneg_right (mem_Iic.mp h_m1_bd) hn_pos.le
    have hδM_lt' : (1 + ε) * powerPartitionConst d * (M : ℝ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1))) < δ₀ :=
      hδM_le_lim.trans_lt (mem_Iio.mp hδM_lt)
    have hδM_exp' : Real.exp ((1 + ε) * powerPartitionConst d * (M : ℝ) /
        ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) ≤ 1 + ξ :=
      (Real.exp_le_exp.mpr (hδM_le_lim.trans (mem_Iic.mp hδM_exp))).trans_eq
        (Real.exp_log (by linarith))
    have hA := power_upper_A_bound (N := N) hd hε hξ_pos hξ_tau hδ₀ (by omega)
      hδM_lt' hδM_exp'
    have hB := power_upper_B_bound (N := N) hd hε (by omega) hM1 h_tail_bd h_log_bd
    have hsum1 := Finset.sum_le_sum h_fl_le
    linarith only [hsum1, h_m_split, h_swap_split, h_m1_sum, hA, hB]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  exact ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ (hn₀ n hn).2⟩

/-- **Inductive upper bound for general power partitions** (Section 4, lines 354–388):
for every real $d > 0$ and $\varepsilon > 0$, there exists $K > 0$ such that for all
$n \in \mathbb{N}$, $p_d(n) \le K \exp\bigl((1 + \varepsilon) c_d n^{1/(d+1)}\bigr)$. -/
theorem exists_powerPartitionCount_le_exp {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (powerPartitionCount d hd n : ℝ) ≤
        K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) := by
  have hc_pos : 0 < powerPartitionConst d := powerPartitionConst_pos hd
  obtain ⟨n₀, _, hstep⟩ := power_upper_step_bound hd hε
  let K : ℝ := 1 + ∑ i ∈ Finset.range (n₀ + 1), (powerPartitionCount d hd i : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn_le : n ≤ n₀
    · have hmem : n ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum (f := fun i ↦ (powerPartitionCount d hd i : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hmem
      have hexp_ge1 : 1 ≤ Real.exp ((1 + ε) * powerPartitionConst d *
          (n : ℝ) ^ (1 / (d + 1))) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (mul_nonneg (by linarith) hc_pos.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (by linarith only [h1] : (powerPartitionCount d hd n : ℝ) ≤ K).trans
        (le_mul_of_one_le_right hK_pos.le hexp_ge1)
    · push Not at hn_le
      have hn_pos : 0 < n := by omega
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hrec : (n : ℝ) * (powerPartitionCount d hd n : ℝ) =
          ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
            (Nat.floor ((m : ℝ) ^ d) : ℝ) *
              ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ) := by
        exact_mod_cast powerPartitionCount_recursion hd n
      have h_ih_sum :
          (∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
              (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                  (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ)) ≤
            K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) *
              ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
                (Nat.floor ((m : ℝ) ^ d) : ℝ) *
                  ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                    Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                      ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hfl_pos : 0 < Nat.floor ((m : ℝ) ^ d) :=
          Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hm.1) hd.le)
        have h_in :
            (∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                (powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) : ℝ)) ≤
              K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) *
                ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
                  Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                    ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hmk_pos : 0 < Nat.floor ((m : ℝ) ^ d) * k := Nat.mul_pos hfl_pos hk.1
          have hmk_le : Nat.floor ((m : ℝ) ^ d) * k ≤ n :=
            (Nat.mul_le_mul_left _ hk.2).trans (Nat.mul_div_le n _)
          have h_ih := ih (n - Nat.floor ((m : ℝ) ^ d) * k) (Nat.sub_lt hn_pos hmk_pos)
          have htang := rpow_one_div_add_one_sub_tangent hd hn_real_pos
            (Nat.cast_nonneg _) (by exact_mod_cast hmk_le)
          have hexp_le :
              Real.exp ((1 + ε) * powerPartitionConst d *
                  ((n - Nat.floor ((m : ℝ) ^ d) * k : ℕ) : ℝ) ^ (1 / (d + 1))) ≤
                Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) *
                  Real.exp (-((1 + ε) * powerPartitionConst d * (k : ℝ) /
                    ((d + 1) * (n : ℝ) ^ (d / (d + 1)))) * (Nat.floor ((m : ℝ) ^ d) : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [Nat.cast_sub hmk_le]
            have hmul := mul_le_mul_of_nonneg_left htang
              (by positivity : 0 ≤ (1 + ε) * powerPartitionConst d)
            refine hmul.trans_eq ?_
            push_cast
            ring
          exact h_ih.trans ((mul_le_mul_of_nonneg_left hexp_le hK_pos.le).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left h_in (Nat.cast_nonneg _)).trans_eq (by ring)
      have h_final : (n : ℝ) * (powerPartitionCount d hd n : ℝ) ≤
          (n : ℝ) * (K * Real.exp ((1 + ε) * powerPartitionConst d *
            (n : ℝ) ^ (1 / (d + 1)))) := by
        have h1 : (n : ℝ) * (powerPartitionCount d hd n : ℝ) ≤
            K * Real.exp ((1 + ε) * powerPartitionConst d * (n : ℝ) ^ (1 / (d + 1))) * (n : ℝ) :=
          (hrec.symm ▸ h_ih_sum).trans
            (mul_le_mul_of_nonneg_left (hstep n hn_le.le) (by positivity))
        exact h1.trans_eq (mul_comm _ _)
      exact le_of_mul_le_mul_left h_final hn_real_pos

/-! ### Section 4 Source-Errata Counterexamples -/

/-- Counterexample showing that truncating the outer recursion sum in Section 4 (line 361) at
$\lfloor (n + 1)^{1/d} - 1 \rfloor$ omits $m = \lfloor (n + 1)^{1/d} \rfloor$ whenever
$(n + 1)^{1/d}$ is not an integer, verified at $(d, n) = (2, 4)$ where the truncated
right-hand side differs from $4 \cdot p_2(4)$ by $4 \cdot p_2(0) = 4$. -/
theorem not_powerPartitionCount_recursion_sub_one :
    let d : ℝ := 2
    let n : ℕ := 4
    n * powerPartitionCount d (by norm_num) n ≠
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d) - 1)),
        Nat.floor ((m : ℝ) ^ d) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            powerPartitionCount d (by norm_num) (n - Nat.floor ((m : ℝ) ^ d) * k) := by
  intro d n heq
  have hrec := powerPartitionCount_recursion (d := d) (by norm_num) n
  have h5 : ((n : ℝ) + 1) = (5 : ℝ) := by dsimp only [n]; norm_num
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfloor4 : Nat.floor ((n + 1 : ℝ) ^ (1 / d)) = 2 := by
    dsimp only [d]
    rw [h5, ← Real.sqrt_eq_rpow, Nat.floor_eq_iff (by positivity)]
    exact ⟨by norm_num; exact hsqrt_ge2, by norm_num; exact hsqrt_lt3⟩
  have hfloor_sub : Nat.floor ((n + 1 : ℝ) ^ (1 / d) - 1) = 1 := by
    dsimp only [d]
    rw [h5, ← Real.sqrt_eq_rpow, Nat.floor_eq_iff (by linarith only [hsqrt_ge2])]
    exact ⟨by norm_num; linarith only [hsqrt_ge2], by norm_num; linarith only [hsqrt_lt3]⟩
  rw [hfloor4] at hrec
  rw [hfloor_sub] at heq
  rw [heq] at hrec
  have h_sum_2 :
      (∑ m ∈ Finset.Icc (1 : ℕ) 2, Nat.floor ((m : ℝ) ^ d) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (n / Nat.floor ((m : ℝ) ^ d)),
            powerPartitionCount d (by norm_num) (n - Nat.floor ((m : ℝ) ^ d) * k)) =
        (∑ m ∈ Finset.Icc (1 : ℕ) 1, Nat.floor ((m : ℝ) ^ d) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (n / Nat.floor ((m : ℝ) ^ d)),
              powerPartitionCount d (by norm_num) (n - Nat.floor ((m : ℝ) ^ d) * k)) +
          4 := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
    dsimp only [d, n]
    have hfl2 : Nat.floor (((2 : ℕ) : ℝ) ^ (2 : ℝ)) = 4 := by norm_num
    rw [hfl2]
    simp
  rw [h_sum_2] at hrec
  omega

/-- Counterexample showing that Section 4 (line 376) cannot choose $\gamma > 0$ satisfying
$\bigl((1 + \gamma \varepsilon)/(1 + \varepsilon)\bigr)^{1 + 1/d} \le 1 - \varepsilon$ for
arbitrary $\varepsilon > 0$ (even for $\varepsilon \in (0, 1)$), failing at
$(d, \varepsilon) = (2, 1/2)$. -/
theorem not_exists_section4_gamma_at_two_half :
    let d : ℝ := 2
    let ε : ℝ := 1 / 2
    ¬ ∃ γ : ℝ, 0 < γ ∧ ((1 + γ * ε) / (1 + ε)) ^ (1 + 1 / d) ≤ 1 - ε := by
  rintro d ε ⟨γ, hγ, hle⟩
  have hgt : (2 / 3 : ℝ) ^ (3 / 2 : ℝ) < ((1 + γ * ε) / (1 + ε)) ^ (1 + 1 / d) := by
    have hbase : (2 / 3 : ℝ) < (1 + γ * ε) / (1 + ε) := by
      dsimp only [ε]
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    have hexp : (1 + 1 / d : ℝ) = 3 / 2 := by dsimp only [d]; norm_num
    conv_rhs => rhs; rw [hexp]
    exact Real.rpow_lt_rpow (by norm_num) hbase (by norm_num)
  have hhalf : (2 / 3 : ℝ) ^ (3 / 2 : ℝ) < 1 / 2 := by
    dsimp only [ε] at hle
    linarith
  have hsq : ((2 / 3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hhalf (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have hlhs : ((2 / 3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 / 27 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs] at hsq
  norm_num at hsq

end Papers.arxiv_2606_06068
