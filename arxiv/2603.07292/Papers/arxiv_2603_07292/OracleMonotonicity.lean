module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadsaber Bahadori, Seyed Pooya
   Shariatpanahi, Behnam Bahrak, "TopRank-Based Delivery Rate Optimization for Coded Caching
   under Non-Uniform Demands", arXiv:2603.07292, https://arxiv.org/abs/2603.07292. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_07292.Defs

import CslibFrontier.Foundations.Analysis.BernoulliInequality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Policy Monotonicity (Lemma 1) and Worked Example (Appendix C)

This module formalizes Lemma 1 (`\label{increaseN_2}`, `main.tex:241-244`), its calculus proof in
Appendix A (`main.tex:303-337`), the resulting oracle candidate-set reduction (`main.tex:238,
386-387`), and the worked numerical example in Appendix C (`\label{Oracle}`, `main.tex:384-401`).

## Main definitions

- `auxG`: the auxiliary function `g(x) = (1 - x) ^ H * (1 + H * x)` (`main.tex:323`).
- `appendixCDemand`: the five-request demand profile `{84, 165, 177, 310, 434}` from Appendix C
  (`main.tex:389`).

## Main results

- `hasDerivAt_auxG`, `deriv_auxG_neg`, `auxG_lt_one`, `sSup_auxG_Ioo`: derivative and strict
  upper bound `g(x) < 1` on `(0, 1)` (`main.tex:323-331`), plus `deriv_auxG_one_of_two_le` and
  `deriv_auxG_one_of_eq_one` documenting the `H = 1` boundary derivative at `x = 1`.
- `hasDerivAt_totalDeliveryRate`, `deriv_totalDeliveryRate_pos`, `strictMonoOn_totalDeliveryRate`,
  `lemma_increaseN_2`: strict monotonicity of the delivery rate in `N₂` for fixed `Hₑ > 0`
  (Lemma 1).
- `exists_oracle_minimizer_at_requested`, `exists_oracle_minimizer_at_requested_or_cache`:
  sufficiency of evaluating only distinct requested files (and at most the cache boundary)
  for the oracle policy (`main.tex:238, 386-387`).
- `appendixC_rates_order`, `appendixC_strict_local_min_not_global`, `appendixC_oracleRate_eq`:
  verification of all five candidate rates, non-convexity / local-minimum behavior, and global
  optimality in Appendix C (`main.tex:389-401`).
-/

public section

namespace Papers.arxiv_2603_07292

open Finset

/-! ### Auxiliary function `g(x) = (1 - x)^H (1 + H x)` (Appendix A, `main.tex:321-331`) -/

/-- The auxiliary function `g(x) = (1 - x)^H (1 + H x)` appearing in the derivative of the delivery
rate with respect to `N₂` (`main.tex:318, 323`). -/
def auxG (H : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ H * (1 + (H : ℝ) * x)

/-- Evaluation of `auxG` at `0`: `g(0) = 1` (`main.tex:330`). -/
@[simp]
theorem auxG_zero (H : ℕ) : auxG H 0 = 1 := by
  simp [auxG]

/-- Weak upper bound `g(x) ≤ 1` for `x ≤ 1`, obtained directly from Bernoulli's inequality in
`CslibFrontier.Foundations.Analysis.BernoulliInequality`. -/
theorem auxG_le_one {x : ℝ} (hx : x ≤ 1) (H : ℕ) : auxG H x ≤ 1 := by
  unfold auxG
  exact Real.one_sub_pow_mul_one_add_mul_le_one hx H

/-- Exact derivative of `auxG H` (`main.tex:324-326`):
`g'(x) = -H (H + 1) x (1 - x)^(H - 1)` for `1 ≤ H`. -/
theorem hasDerivAt_auxG {H : ℕ} (hH : 1 ≤ H) (x : ℝ) :
    HasDerivAt (auxG H) (-(H : ℝ) * ((H : ℝ) + 1) * x * (1 - x) ^ (H - 1)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ H)
      ((H : ℝ) * (1 - x) ^ (H - 1) * (0 - 1)) x :=
    hsub.pow H
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + (H : ℝ) * t) (0 + (H : ℝ) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul (H : ℝ))
  have hmul : HasDerivAt (auxG H)
      (((H : ℝ) * (1 - x) ^ (H - 1) * (0 - 1)) * (1 + (H : ℝ) * x) +
        (1 - x) ^ H * (0 + (H : ℝ) * 1)) x :=
    h1.fun_mul h2
  have hpow : (1 - x) ^ H = (1 - x) ^ (H - 1) * (1 - x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hH, pow_succ]
  have heq : ((H : ℝ) * (1 - x) ^ (H - 1) * (0 - 1)) * (1 + (H : ℝ) * x) +
      (1 - x) ^ H * (0 + (H : ℝ) * 1) =
      -(H : ℝ) * ((H : ℝ) + 1) * x * (1 - x) ^ (H - 1) := by
    rw [hpow]
    ring
  rw [heq] at hmul
  exact hmul

/-- On `(0, 1)`, the derivative `g'(x)` is strictly negative for `1 ≤ H` (`main.tex:326`). -/
theorem deriv_auxG_neg {H : ℕ} (hH : 1 ≤ H) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (auxG H) x < 0 := by
  rw [(hasDerivAt_auxG hH x).deriv]
  have : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have : 0 < 1 - x := sub_pos.mpr hx1
  have hpos : 0 < (H : ℝ) * ((H : ℝ) + 1) * x * (1 - x) ^ (H - 1) := by positivity
  linarith [hpos]

/-- At `x = 0`, `g'(0) = 0` for all `1 ≤ H` (`main.tex:328`). -/
theorem deriv_auxG_zero {H : ℕ} (hH : 1 ≤ H) : deriv (auxG H) 0 = 0 := by
  rw [(hasDerivAt_auxG hH 0).deriv]
  ring

/-- At `x = 1`, `g'(1) = 0` when `2 ≤ H` (`main.tex:328`). -/
theorem deriv_auxG_one_of_two_le {H : ℕ} (hH : 2 ≤ H) : deriv (auxG H) 1 = 0 := by
  rw [(hasDerivAt_auxG (by omega) 1).deriv, sub_self, zero_pow (by omega : H - 1 ≠ 0)]
  ring

/-- Counterexample witness to the unguarded boundary remark `g'(1) = 0` (`main.tex:328`):
when `H = 1`, `g(x) = 1 - x²` and `g'(1) = -2 ≠ 0`. -/
theorem deriv_auxG_one_of_eq_one : deriv (auxG 1) 1 = -2 := by
  rw [(hasDerivAt_auxG le_rfl 1).deriv]
  norm_num

/-- `auxG H` is strictly antitone on `[0, 1]` for `1 ≤ H`. -/
theorem strictAntiOn_auxG {H : ℕ} (hH : 1 ≤ H) : StrictAntiOn (auxG H) (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · have hcont : Continuous (auxG H) := by
      unfold auxG
      fun_prop
    exact hcont.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact deriv_auxG_neg hH hx.1 hx.2

/-- Strict upper bound `g(x) < 1` for all `x ∈ (0, 1)` and `1 ≤ H` (`main.tex:330, 335`). -/
theorem auxG_lt_one {H : ℕ} (hH : 1 ≤ H) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    auxG H x < 1 := by
  have h := strictAntiOn_auxG hH (Set.left_mem_Icc.mpr zero_le_one)
    ⟨le_of_lt hx0, le_of_lt hx1⟩ hx0
  simpa [auxG_zero] using h

/-- Supremum of `g` on `(0, 1)` equals `g(0) = 1` for `1 ≤ H` (`main.tex:330`). -/
theorem sSup_auxG_Ioo {H : ℕ} (hH : 1 ≤ H) : sSup (auxG H '' Set.Ioo 0 1) = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨auxG H (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact le_of_lt (auxG_lt_one hH hx.1 hx.2)
  · have hbdd : BddAbove (auxG H '' Set.Ioo 0 1) :=
      ⟨1, by rintro y ⟨x, hx, rfl⟩; exact le_of_lt (auxG_lt_one hH hx.1 hx.2)⟩
    have hcont : Continuous (auxG H) := by unfold auxG; fun_prop
    by_contra hlt
    push Not at hlt
    set ε := 1 - sSup (auxG H '' Set.Ioo 0 1)
    have hε : 0 < ε := sub_pos.mpr hlt
    have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
    obtain ⟨δ, hδ, hball⟩ := hcont0
    set x := min (1 / 2 : ℝ) (δ / 2)
    have hx0 : 0 < x := lt_min (by norm_num) (half_pos hδ)
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hclose := hball hdist
    rw [auxG_zero, Real.dist_eq, abs_lt] at hclose
    have hle : auxG H x ≤ sSup (auxG H '' Set.Ioo 0 1) :=
      le_csSup hbdd ⟨x, ⟨hx0, hx1⟩, rfl⟩
    linarith

/-! ### Derivative of total delivery rate and Lemma 1 (`\label{increaseN_2}`, `main.tex:241-244`) -/

/-- Exact partial derivative of `totalDeliveryRate N₂ M Hₑ Nₑ` with respect to `N₂`
(`main.tex:313-319`): `∂f/∂N₂ = (1 - g(M / N₂)) / M` for `0 < M < N₂` and `1 ≤ Hₑ`. -/
theorem hasDerivAt_totalDeliveryRate {M N₂ : ℝ} (hM : 0 < M) (hMN : M < N₂) {Hₑ : ℕ}
    (hH : 1 ≤ Hₑ) (Nₑ : ℕ) :
    HasDerivAt (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ)
      ((1 - auxG Hₑ (M / N₂)) / M) N₂ := by
  have hN₂pos : 0 < N₂ := lt_trans hM hMN
  have hN₂ne : N₂ ≠ 0 := ne_of_gt hN₂pos
  have hMne : M ≠ 0 := ne_of_gt hM
  have hev : (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ) =ᶠ[nhds N₂]
      fun t : ℝ ↦ ((t - M) / M) * (1 - (1 - M / t) ^ Hₑ) + ((Nₑ : ℝ) - (Hₑ : ℝ)) := by
    filter_upwards [eventually_ne_nhds hN₂ne] with t ht
    rw [totalDeliveryRate_eq_add, popularDeliveryRate_eq_one_sub ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - M) / M) ((1 - 0) / M) N₂ :=
    ((hasDerivAt_id N₂).fun_sub (hasDerivAt_const N₂ M)).div_const M
  have hdiv : HasDerivAt (fun t : ℝ ↦ M / t) (M * (-(N₂ ^ 2)⁻¹)) N₂ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ M * t⁻¹) (M * (-(N₂ ^ 2)⁻¹)) N₂ :=
      (hasDerivAt_inv hN₂ne).const_mul M
    have hfun : (fun t : ℝ ↦ M * t⁻¹) = (fun t : ℝ ↦ M / t) := by
      ext t; rw [div_eq_mul_inv]
    rw [hfun] at hmul
    exact hmul
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - M / t) (0 - M * (-(N₂ ^ 2)⁻¹)) N₂ :=
    (hasDerivAt_const N₂ (1 : ℝ)).fun_sub hdiv
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - M / t) ^ Hₑ)
      ((Hₑ : ℝ) * (1 - M / N₂) ^ (Hₑ - 1) * (0 - M * (-(N₂ ^ 2)⁻¹))) N₂ :=
    hbase.pow Hₑ
  have h1mpow : HasDerivAt (fun t : ℝ ↦ 1 - (1 - M / t) ^ Hₑ)
      (0 - (Hₑ : ℝ) * (1 - M / N₂) ^ (Hₑ - 1) * (0 - M * (-(N₂ ^ 2)⁻¹))) N₂ :=
    (hasDerivAt_const N₂ (1 : ℝ)).fun_sub hpow
  have hprod := (hlin.fun_mul h1mpow).fun_add (hasDerivAt_const N₂ ((Nₑ : ℝ) - (Hₑ : ℝ)))
  have hpow_split : (1 - M / N₂) ^ Hₑ = (1 - M / N₂) ^ (Hₑ - 1) * (1 - M / N₂) := by
    conv_lhs => rw [← Nat.sub_add_cancel hH, pow_succ]
  convert hprod using 1
  unfold auxG
  rw [hpow_split]
  field_simp [hN₂ne, hMne]
  ring

/-- The derivative `∂f/∂N₂` is strictly positive for `0 < M < N₂` and `1 ≤ Hₑ` (`main.tex:335`). -/
theorem deriv_totalDeliveryRate_pos {M N₂ : ℝ} (hM : 0 < M) (hMN : M < N₂) {Hₑ : ℕ}
    (hH : 1 ≤ Hₑ) (Nₑ : ℕ) :
    0 < deriv (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ) N₂ := by
  rw [(hasDerivAt_totalDeliveryRate hM hMN hH Nₑ).deriv]
  have hx0 : 0 < M / N₂ := div_pos hM (lt_trans hM hMN)
  have hx1 : M / N₂ < 1 := (div_lt_one (lt_trans hM hMN)).mpr hMN
  have hg : auxG Hₑ (M / N₂) < 1 := auxG_lt_one hH hx0 hx1
  exact div_pos (sub_pos.mpr hg) hM

/-- Continuity of `N₂ ↦ totalDeliveryRate N₂ M Hₑ Nₑ` on `[M, ∞)` for `0 < M`. -/
theorem continuousOn_totalDeliveryRate {M : ℝ} (hM : 0 < M) (Hₑ Nₑ : ℕ) :
    ContinuousOn (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ) (Set.Ici M) := by
  have heq : Set.EqOn (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ)
      (fun t : ℝ ↦ ((t - M) / M) * (1 - (1 - M / t) ^ Hₑ) + ((Nₑ : ℝ) - (Hₑ : ℝ)))
      (Set.Ici M) := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hM ht)
    dsimp only
    rw [totalDeliveryRate_eq_add, popularDeliveryRate_eq_one_sub htne]
  refine ContinuousOn.congr ?_ heq
  intro t ht
  have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hM ht)
  have hc1 : ContinuousAt (fun s : ℝ ↦ (s - M) / M) t := by fun_prop
  have hc2 : ContinuousAt (fun s : ℝ ↦ 1 - M / s) t :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id htne)
  have hc3 : ContinuousAt (fun s : ℝ ↦ 1 - (1 - M / s) ^ Hₑ) t :=
    continuousAt_const.sub (hc2.pow Hₑ)
  exact ((hc1.mul hc3).add continuousAt_const).continuousWithinAt

/-- **Lemma 1 (continuous form, `main.tex:241-244, 303-337`)**:
for fixed cache size `M > 0`, fixed `Hₑ ≥ 1` popular requests, and fixed `Nₑ`, the total delivery
rate `N₂ ↦ totalDeliveryRate N₂ M Hₑ Nₑ` is strictly increasing on `[M, ∞)`. -/
theorem strictMonoOn_totalDeliveryRate {M : ℝ} (hM : 0 < M) {Hₑ : ℕ} (hH : 1 ≤ Hₑ) (Nₑ : ℕ) :
    StrictMonoOn (fun t : ℝ ↦ totalDeliveryRate t M Hₑ Nₑ) (Set.Ici M) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici M) (continuousOn_totalDeliveryRate hM Hₑ Nₑ)
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_totalDeliveryRate_pos hM hx hH Nₑ

/-- **Lemma 1 (discrete oracle form, `main.tex:241-244`)**:
increasing the size of the popular prefix group from `n₁` to `n₂` (`M ≤ n₁ < n₂ ≤ N`) without
adding any new requested files (`Hₑ(n₁) = Hₑ(n₂) ≥ 1`) strictly increases the delivery rate. -/
theorem lemma_increaseN_2 {K N n₁ n₂ : ℕ} {M : ℝ} {d : Fin K → Fin N}
    (hM : 0 < M) (hMn₁ : M ≤ (n₁ : ℝ)) (hn₁₂ : n₁ < n₂) (hn₂N : n₂ ≤ N)
    (hHpos : 1 ≤ popularRequests d (prefixGroup N n₁))
    (hHeq : popularRequests d (prefixGroup N n₁) = popularRequests d (prefixGroup N n₂)) :
    groupDeliveryRate M d (prefixGroup N n₁) < groupDeliveryRate M d (prefixGroup N n₂) := by
  have hcard₁ : (prefixGroup N n₁).card = n₁ :=
    card_prefixGroup_of_le (le_trans (le_of_lt hn₁₂) hn₂N)
  have hcard₂ : (prefixGroup N n₂).card = n₂ := card_prefixGroup_of_le hn₂N
  have hMn₂ : M < (n₂ : ℝ) := lt_of_le_of_lt hMn₁ (Nat.cast_lt.mpr hn₁₂)
  rw [groupDeliveryRate_eq_totalDeliveryRate_of_le (by rw [hcard₁]; exact hMn₁),
    groupDeliveryRate_eq_totalDeliveryRate (by rw [hcard₂]; exact hMn₂),
    hcard₁, hcard₂, ← hHeq]
  exact strictMonoOn_totalDeliveryRate hM hHpos (distinctRequests d)
    hMn₁ (le_of_lt hMn₂) (Nat.cast_lt.mpr hn₁₂)

/-! ### Oracle candidate-set reduction (§IV, `main.tex:238`; Appendix C, `main.tex:386-387`) -/

/-- Removing an unrequested boundary file `n` at prefix size `n + 1 > M` strictly reduces the
delivery rate whenever at least one requested file lies in `prefixGroup N n`. -/
theorem oracle_no_unrequested_above_cache {K N n : ℕ} {M : ℝ} {d : Fin K → Fin N}
    (hM : 0 < M) (hnN : n < N) (hMn : M < ((n + 1 : ℕ) : ℝ))
    (hHpos : 1 ≤ popularRequests d (prefixGroup N n))
    (hnot : ⟨n, hnN⟩ ∉ requestedFiles d) :
    groupDeliveryRate M d (prefixGroup N n) <
      groupDeliveryRate M d (prefixGroup N (n + 1)) := by
  have hHeq : popularRequests d (prefixGroup N n) =
      popularRequests d (prefixGroup N (n + 1)) := by
    rw [prefixGroup_succ hnN, popularRequests_insert_of_notMem d _ hnot]
  by_cases hMle : M ≤ (n : ℝ)
  · exact lemma_increaseN_2 hM hMle (Nat.lt_succ_self n) (Nat.succ_le_of_lt hnN) hHpos hHeq
  · push Not at hMle
    have hcard₁ : (prefixGroup N n).card = n := card_prefixGroup_of_le (le_of_lt hnN)
    have hcard₂ : (prefixGroup N (n + 1)).card = n + 1 :=
      card_prefixGroup_of_le (Nat.succ_le_of_lt hnN)
    rw [groupDeliveryRate_of_le (by rw [hcard₁]; exact le_of_lt hMle),
      groupDeliveryRate_eq_totalDeliveryRate (by rw [hcard₂]; exact hMn),
      hcard₂, totalDeliveryRate_eq_add]
    have hsum : (unpopularRequests d (prefixGroup N n) : ℝ) =
        (distinctRequests d : ℝ) - (popularRequests d (prefixGroup N (n + 1)) : ℝ) := by
      have hnat := popularRequests_add_unpopularRequests d (prefixGroup N n)
      rw [hHeq] at hnat
      have hcast : (popularRequests d (prefixGroup N (n + 1)) : ℝ) +
          (unpopularRequests d (prefixGroup N n) : ℝ) = (distinctRequests d : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hHpos' : 1 ≤ popularRequests d (prefixGroup N (n + 1)) := by omega
    have hpos := popularDeliveryRate_pos hM hMn hHpos'
    linarith

/-- Any prefix group containing zero requested files is strictly suboptimal whenever `K ≥ 1`:
including any requested file `i` strictly decreases the delivery rate. -/
theorem oracle_zero_popularRequests_suboptimal {K N n₂ : ℕ} {M : ℝ} {d : Fin K → Fin N}
    (hM : 0 < M) (hH0 : popularRequests d (prefixGroup N n₂) = 0)
    {i : Fin N} (hi : i ∈ requestedFiles d) :
    groupDeliveryRate M d (prefixGroup N (i.val + 1)) <
      groupDeliveryRate M d (prefixGroup N n₂) := by
  have hunpop : unpopularRequests d (prefixGroup N n₂) = distinctRequests d := by
    have h := popularRequests_add_unpopularRequests d (prefixGroup N n₂)
    omega
  have hr₂ : groupDeliveryRate M d (prefixGroup N n₂) = (distinctRequests d : ℝ) := by
    by_cases hlt : M < ((prefixGroup N n₂).card : ℝ)
    · rw [groupDeliveryRate_eq_totalDeliveryRate hlt, totalDeliveryRate_eq_add, hH0,
        popularDeliveryRate_zero]
      simp
    · push Not at hlt
      rw [groupDeliveryRate_of_le hlt, hunpop]
  have hHpos : 1 ≤ popularRequests d (prefixGroup N (i.val + 1)) :=
    popularRequests_pos_iff.mpr ⟨i, hi, mem_prefixGroup_iff.mpr (Nat.lt_succ_self _)⟩
  rw [hr₂]
  by_cases hlt : M < ((prefixGroup N (i.val + 1)).card : ℝ)
  · rw [groupDeliveryRate_eq_totalDeliveryRate hlt]
    exact totalDeliveryRate_lt_distinctRequests hM hlt hHpos
  · push Not at hlt
    rw [groupDeliveryRate_of_le hlt]
    have hadd := popularRequests_add_unpopularRequests d (prefixGroup N (i.val + 1))
    have hnat : unpopularRequests d (prefixGroup N (i.val + 1)) < distinctRequests d := by omega
    exact_mod_cast hnat

/-- **Oracle search-space reduction (`main.tex:238, 386-387`)**: when `K ≥ 1`, `M > 0`, and all
requested files have 1-based index exceeding `M`, the oracle minimum rate `oracleRate M d` is
attained at `n₂ = i.val + 1` for some requested file `i ∈ requestedFiles d` (at most `Nₑ(d)`
candidates). -/
theorem exists_oracle_minimizer_at_requested {K N : ℕ} {M : ℝ} {d : Fin K → Fin N}
    (hM : 0 < M) (hK : 0 < K) (hgt : ∀ i ∈ requestedFiles d, M < (i.val + 1 : ℝ)) :
    ∃ i ∈ requestedFiles d,
      groupDeliveryRate M d (prefixGroup N (i.val + 1)) = oracleRate M d := by
  classical
  have hex : ∃ n₂, n₂ ≤ N ∧ groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d := by
    obtain ⟨n₂, hn₂, hmin⟩ := exists_oracle_minimizer M d
    exact ⟨n₂, hn₂, hmin⟩
  set n₂ := Nat.find hex
  have hn₂spec : n₂ ≤ N ∧ groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d :=
    Nat.find_spec hex
  have hreq_ne : (requestedFiles d).Nonempty :=
    ⟨d ⟨0, hK⟩, mem_requestedFiles_iff.mpr ⟨⟨0, hK⟩, rfl⟩⟩
  have hHpos : 1 ≤ popularRequests d (prefixGroup N n₂) := by
    by_contra h0
    have hH0 : popularRequests d (prefixGroup N n₂) = 0 := by omega
    obtain ⟨i₀, hi₀⟩ := hreq_ne
    have hlt := oracle_zero_popularRequests_suboptimal hM hH0 hi₀
    have hle := oracleRate_le_prefix M d (Nat.succ_le_of_lt i₀.isLt)
    linarith [hn₂spec.2]
  obtain ⟨j, hjreq, hjpre⟩ := popularRequests_pos_iff.mp hHpos
  have hjlt : j.val < n₂ := mem_prefixGroup_iff.mp hjpre
  have hMn₂ : M < (n₂ : ℝ) := by
    have hjgt := hgt j hjreq
    have hjle : (j.val + 1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjlt
    linarith
  obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
  rw [Nat.succ_eq_add_one] at hn_eq
  have hnN : n < N := by omega
  let bdy : Fin N := ⟨n, hnN⟩
  by_cases hbdy : bdy ∈ requestedFiles d
  · refine ⟨bdy, hbdy, ?_⟩
    change groupDeliveryRate M d (prefixGroup N (n + 1)) = oracleRate M d
    rw [← hn_eq]
    exact hn₂spec.2
  · exfalso
    have hHeq : popularRequests d (prefixGroup N n) =
        popularRequests d (prefixGroup N (n + 1)) := by
      rw [prefixGroup_succ hnN, popularRequests_insert_of_notMem d _ hbdy]
    have hMn : M < ((n + 1 : ℕ) : ℝ) := by rw [← hn_eq]; exact hMn₂
    have hHpos' : 1 ≤ popularRequests d (prefixGroup N n) := by
      rw [hHeq, ← hn_eq]; exact hHpos
    have hlt := oracle_no_unrequested_above_cache hM hnN hMn hHpos' hbdy
    have hle := oracleRate_le_prefix M d (le_of_lt hnN)
    rw [hn_eq] at hn₂spec
    linarith [hn₂spec.2]

/-- General oracle search-space reduction without assuming requested indices exceed `M`:
the oracle minimum is attained either at a prefix size `n₂ ≤ M` (all popular files fit in cache)
or at `n₂ = i.val + 1` for some requested file `i ∈ requestedFiles d`. -/
theorem exists_oracle_minimizer_at_requested_or_cache {K N : ℕ} {M : ℝ} {d : Fin K → Fin N}
    (hM : 0 < M) (hK : 0 < K) :
    (∃ n₂ ≤ N, (n₂ : ℝ) ≤ M ∧ groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d) ∨
    (∃ i ∈ requestedFiles d,
      groupDeliveryRate M d (prefixGroup N (i.val + 1)) = oracleRate M d) := by
  classical
  have hex : ∃ n₂, n₂ ≤ N ∧ groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d := by
    obtain ⟨n₂, hn₂, hmin⟩ := exists_oracle_minimizer M d
    exact ⟨n₂, hn₂, hmin⟩
  set n₂ := Nat.find hex
  have hn₂spec : n₂ ≤ N ∧ groupDeliveryRate M d (prefixGroup N n₂) = oracleRate M d :=
    Nat.find_spec hex
  by_cases hle : (n₂ : ℝ) ≤ M
  · exact Or.inl ⟨n₂, hn₂spec.1, hle, hn₂spec.2⟩
  · push Not at hle
    have hreq_ne : (requestedFiles d).Nonempty :=
      ⟨d ⟨0, hK⟩, mem_requestedFiles_iff.mpr ⟨⟨0, hK⟩, rfl⟩⟩
    have hHpos : 1 ≤ popularRequests d (prefixGroup N n₂) := by
      by_contra h0
      have hH0 : popularRequests d (prefixGroup N n₂) = 0 := by omega
      obtain ⟨i₀, hi₀⟩ := hreq_ne
      have hlt := oracle_zero_popularRequests_suboptimal hM hH0 hi₀
      have hle' := oracleRate_le_prefix M d (Nat.succ_le_of_lt i₀.isLt)
      linarith [hn₂spec.2]
    have hn₂ne : n₂ ≠ 0 := by
      intro hzero
      rw [hzero] at hle
      simp at hle
      linarith
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn₂ne
    rw [Nat.succ_eq_add_one] at hn_eq
    have hnN : n < N := by omega
    let bdy : Fin N := ⟨n, hnN⟩
    by_cases hbdy : bdy ∈ requestedFiles d
    · refine Or.inr ⟨bdy, hbdy, ?_⟩
      change groupDeliveryRate M d (prefixGroup N (n + 1)) = oracleRate M d
      rw [← hn_eq]
      exact hn₂spec.2
    · exfalso
      have hHeq : popularRequests d (prefixGroup N n) =
          popularRequests d (prefixGroup N (n + 1)) := by
        rw [prefixGroup_succ hnN, popularRequests_insert_of_notMem d _ hbdy]
      have hMn : M < ((n + 1 : ℕ) : ℝ) := by rw [← hn_eq]; exact hle
      have hHpos' : 1 ≤ popularRequests d (prefixGroup N n) := by
        rw [hHeq, ← hn_eq]; exact hHpos
      have hlt := oracle_no_unrequested_above_cache hM hnN hMn hHpos' hbdy
      have hle' := oracleRate_le_prefix M d (le_of_lt hnN)
      rw [hn_eq] at hn₂spec
      linarith [hn₂spec.2]

/-! ### Appendix C worked example (`\label{Oracle}`, `main.tex:384-401`) -/

/-- The 5-user demand profile `{84, 165, 177, 310, 434}` (0-indexed in `Fin 434`) from Appendix C
(`main.tex:389`). -/
def appendixCDemand : Fin 5 → Fin 434
  | ⟨0, _⟩ => ⟨83, by omega⟩
  | ⟨1, _⟩ => ⟨164, by omega⟩
  | ⟨2, _⟩ => ⟨176, by omega⟩
  | ⟨3, _⟩ => ⟨309, by omega⟩
  | ⟨4, _⟩ => ⟨433, by omega⟩

private theorem appendixC_requestedFiles :
    requestedFiles appendixCDemand =
      {⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩, ⟨433, by omega⟩} := by
  ext x
  rw [mem_requestedFiles_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [appendixCDemand]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨3, by omega⟩, rfl⟩
    · exact ⟨⟨4, by omega⟩, rfl⟩

/-- Appendix C: the 5 requested files are distinct (`Nₑ(d) = 5`, `main.tex:389`). -/
theorem appendixC_distinctRequests : distinctRequests appendixCDemand = 5 := by
  rw [distinctRequests_eq_card, appendixC_requestedFiles]
  decide

private theorem appendixC_popularRequests_84 :
    popularRequests appendixCDemand (prefixGroup 434 84) = 1 := by
  rw [popularRequests_eq_card, appendixC_requestedFiles]
  have h : ({⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩,
      ⟨433, by omega⟩} : Finset (Fin 434)) ∩ prefixGroup 434 84 = {⟨83, by omega⟩} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_prefixGroup_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;> simp_all
    · rintro rfl; simp
  rw [h, card_singleton]

private theorem appendixC_popularRequests_165 :
    popularRequests appendixCDemand (prefixGroup 434 165) = 2 := by
  rw [popularRequests_eq_card, appendixC_requestedFiles]
  have h : ({⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩,
      ⟨433, by omega⟩} : Finset (Fin 434)) ∩ prefixGroup 434 165 =
      {⟨83, by omega⟩, ⟨164, by omega⟩} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_prefixGroup_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp
  rw [h]
  decide

private theorem appendixC_popularRequests_177 :
    popularRequests appendixCDemand (prefixGroup 434 177) = 3 := by
  rw [popularRequests_eq_card, appendixC_requestedFiles]
  have h : ({⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩,
      ⟨433, by omega⟩} : Finset (Fin 434)) ∩ prefixGroup 434 177 =
      {⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_prefixGroup_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;> simp_all
    · rintro (rfl | rfl | rfl) <;> simp
  rw [h]
  decide

private theorem appendixC_popularRequests_310 :
    popularRequests appendixCDemand (prefixGroup 434 310) = 4 := by
  rw [popularRequests_eq_card, appendixC_requestedFiles]
  have h : ({⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩,
      ⟨433, by omega⟩} : Finset (Fin 434)) ∩ prefixGroup 434 310 =
      {⟨83, by omega⟩, ⟨164, by omega⟩, ⟨176, by omega⟩, ⟨309, by omega⟩} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_prefixGroup_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [h]
  decide

private theorem appendixC_popularRequests_434 :
    popularRequests appendixCDemand (prefixGroup 434 434) = 5 := by
  rw [prefixGroup_eq_univ le_rfl, popularRequests_univ, appendixC_distinctRequests]

/-- Appendix C (`main.tex:391-395`): verified 4-decimal interval enclosures for all five candidate
oracle delivery rates (`4.9881`, `4.9819`, `4.9662`, `4.9678`, `4.9655`). -/
theorem appendixC_rate_enclosures :
    (4.98805 < totalDeliveryRate 84 1 1 5 ∧ totalDeliveryRate 84 1 1 5 < 4.98815) ∧
    (4.98185 < totalDeliveryRate 165 1 2 5 ∧ totalDeliveryRate 165 1 2 5 < 4.98195) ∧
    (4.96615 < totalDeliveryRate 177 1 3 5 ∧ totalDeliveryRate 177 1 3 5 < 4.96625) ∧
    (4.96775 < totalDeliveryRate 310 1 4 5 ∧ totalDeliveryRate 310 1 4 5 < 4.96785) ∧
    (4.96545 < totalDeliveryRate 434 1 5 5 ∧ totalDeliveryRate 434 1 5 5 < 4.96555) := by
  simp only [totalDeliveryRate_eq_add, popularDeliveryRate_eq_one_sub (by norm_num : (84 : ℝ) ≠ 0),
    popularDeliveryRate_eq_one_sub (by norm_num : (165 : ℝ) ≠ 0),
    popularDeliveryRate_eq_one_sub (by norm_num : (177 : ℝ) ≠ 0),
    popularDeliveryRate_eq_one_sub (by norm_num : (310 : ℝ) ≠ 0),
    popularDeliveryRate_eq_one_sub (by norm_num : (434 : ℝ) ≠ 0)]
  norm_num

/-- Appendix C (`main.tex:391-395, 401`): strict ordering of the five candidate rates
`R(434, 5) < R(177, 3) < R(310, 4) < R(165, 2) < R(84, 1)`. -/
theorem appendixC_rates_order :
    totalDeliveryRate 434 1 5 5 < totalDeliveryRate 177 1 3 5 ∧
    totalDeliveryRate 177 1 3 5 < totalDeliveryRate 310 1 4 5 ∧
    totalDeliveryRate 310 1 4 5 < totalDeliveryRate 165 1 2 5 ∧
    totalDeliveryRate 165 1 2 5 < totalDeliveryRate 84 1 1 5 := by
  obtain ⟨⟨h84l, _⟩, ⟨h165l, h165u⟩, ⟨h177l, h177u⟩, ⟨h310l, h310u⟩, ⟨_, h434u⟩⟩ :=
    appendixC_rate_enclosures
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Appendix C (`main.tex:238, 401`): the third candidate (`N₂ = 177, Hₑ = 3`) is a strict local
minimum among the five sorted requested cutoffs yet is strictly suboptimal compared to the fifth
candidate (`N₂ = 434, Hₑ = 5`), demonstrating non-convexity of the oracle objective. -/
theorem appendixC_strict_local_min_not_global :
    totalDeliveryRate 177 1 3 5 < totalDeliveryRate 165 1 2 5 ∧
    totalDeliveryRate 177 1 3 5 < totalDeliveryRate 310 1 4 5 ∧
    totalDeliveryRate 434 1 5 5 < totalDeliveryRate 177 1 3 5 := by
  obtain ⟨h1, h2, h3, _⟩ := appendixC_rates_order
  exact ⟨lt_trans h2 h3, h2, h1⟩

/-- Appendix C (`main.tex:395`): the global oracle delivery rate for `appendixCDemand` with
`M = 1` is attained at `N₂ = 434` (`A_p = {84, 165, 177, 310, 434}`). -/
theorem appendixC_oracleRate_eq :
    oracleRate 1 appendixCDemand = totalDeliveryRate 434 1 5 5 := by
  have hgt : ∀ i ∈ requestedFiles appendixCDemand, (1 : ℝ) < (i.val + 1 : ℝ) := by
    intro i hi
    rw [appendixC_requestedFiles] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨i, hi, hmin⟩ := exists_oracle_minimizer_at_requested (by norm_num : (0 : ℝ) < 1)
    (by omega : 0 < 5) hgt
  have hr434 : groupDeliveryRate 1 appendixCDemand (prefixGroup 434 434) =
      totalDeliveryRate 434 1 5 5 := by
    rw [groupDeliveryRate_eq_totalDeliveryRate (by rw [card_prefixGroup_of_le le_rfl]; norm_num),
      card_prefixGroup_of_le le_rfl, appendixC_popularRequests_434, appendixC_distinctRequests]
    norm_num
  have hle : oracleRate 1 appendixCDemand ≤ totalDeliveryRate 434 1 5 5 := by
    rw [← hr434]
    exact oracleRate_le_prefix 1 appendixCDemand le_rfl
  obtain ⟨h434_177, h177_310, h310_165, h165_84⟩ := appendixC_rates_order
  rw [appendixC_requestedFiles] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hge : totalDeliveryRate 434 1 5 5 ≤ oracleRate 1 appendixCDemand := by
    rw [← hmin]
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · have hr84 : groupDeliveryRate 1 appendixCDemand (prefixGroup 434 84) =
          totalDeliveryRate 84 1 1 5 := by
        rw [groupDeliveryRate_eq_totalDeliveryRate
            (by rw [card_prefixGroup_of_le (by omega)]; norm_num),
          card_prefixGroup_of_le (by omega), appendixC_popularRequests_84,
          appendixC_distinctRequests]
        norm_num
      change totalDeliveryRate 434 1 5 5 ≤ groupDeliveryRate 1 appendixCDemand (prefixGroup 434 84)
      rw [hr84]; linarith
    · have hr165 : groupDeliveryRate 1 appendixCDemand (prefixGroup 434 165) =
          totalDeliveryRate 165 1 2 5 := by
        rw [groupDeliveryRate_eq_totalDeliveryRate
            (by rw [card_prefixGroup_of_le (by omega)]; norm_num),
          card_prefixGroup_of_le (by omega), appendixC_popularRequests_165,
          appendixC_distinctRequests]
        norm_num
      change totalDeliveryRate 434 1 5 5 ≤
        groupDeliveryRate 1 appendixCDemand (prefixGroup 434 165)
      rw [hr165]; linarith
    · have hr177 : groupDeliveryRate 1 appendixCDemand (prefixGroup 434 177) =
          totalDeliveryRate 177 1 3 5 := by
        rw [groupDeliveryRate_eq_totalDeliveryRate
            (by rw [card_prefixGroup_of_le (by omega)]; norm_num),
          card_prefixGroup_of_le (by omega), appendixC_popularRequests_177,
          appendixC_distinctRequests]
        norm_num
      change totalDeliveryRate 434 1 5 5 ≤
        groupDeliveryRate 1 appendixCDemand (prefixGroup 434 177)
      rw [hr177]; linarith
    · have hr310 : groupDeliveryRate 1 appendixCDemand (prefixGroup 434 310) =
          totalDeliveryRate 310 1 4 5 := by
        rw [groupDeliveryRate_eq_totalDeliveryRate
            (by rw [card_prefixGroup_of_le (by omega)]; norm_num),
          card_prefixGroup_of_le (by omega), appendixC_popularRequests_310,
          appendixC_distinctRequests]
        norm_num
      change totalDeliveryRate 434 1 5 5 ≤
        groupDeliveryRate 1 appendixCDemand (prefixGroup 434 310)
      rw [hr310]; linarith
    · change totalDeliveryRate 434 1 5 5 ≤
        groupDeliveryRate 1 appendixCDemand (prefixGroup 434 434)
      rw [hr434]
  exact le_antisymm hle hge

end Papers.arxiv_2603_07292
