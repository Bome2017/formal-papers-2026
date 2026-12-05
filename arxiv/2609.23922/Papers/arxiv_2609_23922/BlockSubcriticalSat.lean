module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.BlockSubcriticalLight

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subcritical Lower Bounds: Limiting Moment and Budget-Saturated Weight Sequence

This module formalizes the limiting moment constant $\mathfrak{M}_{\alpha,\beta,D,h}$ and
Step 1 of `\label{prop:lower2}` ($h\alpha > 1$, $0 < \beta < 1$, $\beta \le \alpha$) from Jae Oh
Woo's paper *"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion
principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.blockLimMoment`,
  `Papers.arxiv_2609_23922.one_le_blockLimMoment`,
  `Papers.arxiv_2609_23922.blockLimMoment_pos`:
  limiting Rényi moment $\mathfrak{M}_{\alpha,\beta,D,h} \ge 1$.
* `Papers.arxiv_2609_23922.blockSatQ`,
  `Papers.arxiv_2609_23922.blockSatQ_mem_Ioo`,
  `Papers.arxiv_2609_23922.eventually_blockSatQ_eq`,
  `Papers.arxiv_2609_23922.eventually_renyiEntropy_blockSatQ_le`:
  budget-saturating weight sequence $q_N \in (0, 1)$ solving
  $H_\beta(Y^{(q_N)}_{F,N}) = D$.
* `Papers.arxiv_2609_23922.tendsto_blockSatQ_zero`,
  `Papers.arxiv_2609_23922.tendsto_blockSatQ_scaled`,
  `Papers.arxiv_2609_23922.tendsto_blockSatQ_ratio`:
  sharp asymptotic $q_N \sim L^{1/\beta} (|F| N)^{-(1-\beta)/\beta}$.

## Source correspondence

* `\label{sec:supcrit}` (`\label{eq:frakM}` and Step 1 of `\label{prop:lower2}`),
  `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section LimitingMomentAndSaturation

/-- Limiting Rényi moment $\mathfrak{M}_{\alpha,\beta,D,h}$ along the budget-saturated
separated-block construction. -/
noncomputable def blockLimMoment (α β D : ℝ) (h : ℕ) : ℝ :=
  if α = β then
    ∑ l ∈ Finset.range (h + 1),
      ((Nat.descFactorial h l : ℝ) ^ α / (l.factorial : ℝ)) *
        (Real.exp ((1 - β) * D) - 1) ^ l
  else 1

/-- Definitional unfolding of `blockLimMoment`. -/
theorem blockLimMoment_def (α β D : ℝ) (h : ℕ) :
    blockLimMoment α β D h =
      if α = β then
        ∑ l ∈ Finset.range (h + 1),
          ((Nat.descFactorial h l : ℝ) ^ α / (l.factorial : ℝ)) *
            (Real.exp ((1 - β) * D) - 1) ^ l
      else 1 := by rfl

/-- Always `1 ≤ blockLimMoment α β D h` for `β < 1` and `0 ≤ D`. -/
theorem one_le_blockLimMoment (α : ℝ) {β D : ℝ} (hβ1 : β < 1) (hD0 : 0 ≤ D)
    (h : ℕ) : 1 ≤ blockLimMoment α β D h := by
  rw [blockLimMoment_def]; split_ifs with hαβ
  · have hL_nn : 0 ≤ Real.exp ((1 - β) * D) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sub_pos.mpr hβ1).le hD0))
    have hterm0 : ((Nat.descFactorial h 0 : ℝ) ^ α / ((0 : ℕ).factorial : ℝ)) *
        (Real.exp ((1 - β) * D) - 1) ^ 0 = 1 := by simp
    refine le_trans (le_of_eq hterm0.symm) (Finset.single_le_sum
      (f := fun l ↦ ((Nat.descFactorial h l : ℝ) ^ α / (l.factorial : ℝ)) *
        (Real.exp ((1 - β) * D) - 1) ^ l) (fun l _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.zero_lt_succ h)))
  · exact le_rfl

/-- Strict positivity `0 < blockLimMoment α β D h` for `β < 1` and `0 ≤ D`. -/
theorem blockLimMoment_pos (α : ℝ) {β D : ℝ} (hβ1 : β < 1) (hD0 : 0 ≤ D)
    (h : ℕ) : 0 < blockLimMoment α β D h :=
  zero_lt_one.trans_le (one_le_blockLimMoment α hβ1 hD0 h)

private lemma exists_blockPowSum_eq (Fcard N : ℕ) {β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D)
    (hbig : Real.exp ((1 - β) * D) < ((Fcard : ℝ) * N) ^ (1 - β)) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      (1 - q) ^ β + ((Fcard : ℝ) * N) ^ (1 - β) * q ^ β = Real.exp ((1 - β) * D) := by
  let f : ℝ → ℝ := fun q ↦ (1 - q) ^ β + ((Fcard : ℝ) * N) ^ (1 - β) * q ^ β
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (((Real.continuous_rpow_const hβ0.le).comp (continuous_const.sub continuous_id)).add
      (continuous_const.mul ((Real.continuous_rpow_const hβ0.le).comp continuous_id))).continuousOn
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [sub_zero, Real.one_rpow, Real.zero_rpow hβ0.ne', mul_zero, add_zero]
  have hf1 : f 1 = ((Fcard : ℝ) * N) ^ (1 - β) := by
    dsimp only [f]; rw [sub_self, Real.zero_rpow hβ0.ne', zero_add, Real.one_rpow, mul_one]
  have hexp_gt1 : 1 < Real.exp ((1 - β) * D) :=
    Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ1) hD)
  exact intermediate_value_Ioo zero_le_one hf_cont ⟨hf0 ▸ hexp_gt1, hf1 ▸ hbig⟩

/-- Budget-saturating weight sequence $q_N \in (0, 1)$ solving
$P_\beta(Y^{(q_N)}_{F,N}) = e^{(1-\beta)D}$ for all sufficiently large $N$. -/
noncomputable def blockSatQ (F : Finset ℤ) (β D : ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ F.card ∧ 1 ≤ N ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      Real.exp ((1 - β) * D) < ((F.card : ℝ) * N) ^ (1 - β)
  then Classical.epsilon (fun q : ℝ ↦ q ∈ Set.Ioo (0 : ℝ) 1 ∧
    (1 - q) ^ β + ((F.card : ℝ) * N) ^ (1 - β) * q ^ β = Real.exp ((1 - β) * D))
  else 1 / 2

/-- Definitional unfolding of `blockSatQ`. -/
theorem blockSatQ_def (F : Finset ℤ) (β D : ℝ) (N : ℕ) :
    blockSatQ F β D N =
      if 1 ≤ F.card ∧ 1 ≤ N ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
          Real.exp ((1 - β) * D) < ((F.card : ℝ) * N) ^ (1 - β)
      then Classical.epsilon (fun q : ℝ ↦ q ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 - q) ^ β + ((F.card : ℝ) * N) ^ (1 - β) * q ^ β = Real.exp ((1 - β) * D))
      else 1 / 2 := by rfl

theorem blockSatQ_mem_Ioo (F : Finset ℤ) (β D : ℝ) (N : ℕ) :
    blockSatQ F β D N ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [blockSatQ_def]; split_ifs with h
  · exact (Classical.epsilon_spec
      (exists_blockPowSum_eq F.card N h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).1
  · constructor <;> norm_num

theorem eventually_blockSatQ_eq (F : Finset ℤ) (hF : F.Nonempty) {β D : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hD : 0 < D) :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧
      (1 - blockSatQ F β D N) ^ β +
        ((F.card : ℝ) * N) ^ (1 - β) * (blockSatQ F β D N) ^ β = Real.exp ((1 - β) * D) := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (1 - β)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp
      (Filter.Tendsto.const_mul_atTop hF_pos tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1,
    hlim.eventually (Filter.eventually_gt_atTop (Real.exp ((1 - β) * D)))] with N hN1 hbig
  refine ⟨hN1, ?_⟩
  have hcond : 1 ≤ F.card ∧ 1 ≤ N ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      Real.exp ((1 - β) * D) < ((F.card : ℝ) * N) ^ (1 - β) :=
    ⟨hF.card_pos, hN1, hβ0, hβ1, hD, hbig⟩
  rw [blockSatQ_def, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hcond)]
  exact (Classical.epsilon_spec
    (exists_blockPowSum_eq F.card N hβ0 hβ1 hD hbig)).2

theorem eventually_renyiEntropy_blockSatQ_le {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (hN : 1 ≤ N),
      renyiEntropy β (blockWeightPMF F hF B hN (blockSatQ F β D N)) ≤ ENNReal.ofReal D := by
  filter_upwards [eventually_blockSatQ_eq F hF hβ0 hβ1 hD] with N ⟨_, hsat⟩ hN
  rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
  rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le]
  have hfin : renyiMoment β (separatedBlockPMF F hF B hN hq0.le hq1.le) ≠ ⊤ := by
    rw [renyiMoment_def, ← powerSum_def]
    exact powerSum_separatedBlockPMF_ne_top hh hF hFM hB hN hq0.le hq1.le hβ0
  obtain ⟨hE, _⟩ := renyiEntropy_eq_ofReal_of_ne_one _ hβ0 hβ1.ne hfin
  have hP : (renyiMoment β (separatedBlockPMF F hF B hN hq0.le hq1.le)).toReal =
      Real.exp ((1 - β) * D) := by
    have hrr : realPowerSum β (separatedBlockPMF F hF B hN hq0.le hq1.le) =
        realRenyiMoment β (separatedBlockPMF F hF B hN hq0.le hq1.le) := by
      rw [realPowerSum_def, realRenyiMoment_def, powerSum_def, renyiMoment_def]
    rw [← realRenyiMoment_def, ← hrr,
      realPowerSum_separatedBlockPMF hh hF hFM hB hN hq0.le hq1.le hβ0]
    exact hsat
  rw [hE, hP, Real.log_exp, inv_mul_cancel_left₀ (sub_pos.mpr hβ1).ne']

theorem tendsto_blockSatQ_zero (F : Finset ℤ) (hF : F.Nonempty) {β D : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hD : 0 < D) :
    Filter.Tendsto (blockSatQ F β D) Filter.atTop (nhds 0) := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hub_lim : Filter.Tendsto
      (fun N : ℕ ↦ (Real.exp ((1 - β) * D) * ((F.card : ℝ) * N) ^ (-(1 - β))) ^ (1 / β))
      Filter.atTop (nhds 0) := by
    have hpow_lim : Filter.Tendsto (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (-(1 - β)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp
        (Filter.Tendsto.const_mul_atTop hF_pos tendsto_natCast_atTop_atTop)
    have h0 : (Real.exp ((1 - β) * D) * (0 : ℝ)) ^ (1 / β) = 0 := by
      rw [mul_zero, Real.zero_rpow (one_div_ne_zero hβ0.ne')]
    have hct := (Real.continuous_rpow_const (one_div_nonneg.mpr hβ0.le)).continuousAt
      (x := Real.exp ((1 - β) * D) * 0) |>.tendsto
    rw [h0] at hct
    exact hct.comp (hpow_lim.const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · exact Eventually.of_forall fun N ↦ (Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N)).1.le
  · filter_upwards [eventually_blockSatQ_eq F hF hβ0 hβ1 hD] with N ⟨hN1, hsat⟩
    rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
    have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos (Nat.cast_pos.mpr hN1)
    have hq_pow : (blockSatQ F β D N) ^ β ≤
        Real.exp ((1 - β) * D) * ((F.card : ℝ) * N) ^ (-(1 - β)) := by
      have h1_nn : 0 ≤ (1 - blockSatQ F β D N) ^ β :=
        Real.rpow_nonneg (sub_nonneg.mpr hq1.le) β
      have hle : ((F.card : ℝ) * N) ^ (1 - β) * (blockSatQ F β D N) ^ β ≤
          Real.exp ((1 - β) * D) := by linarith
      rw [Real.rpow_neg hFN_pos.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hFN_pos _)).mpr hle
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hq0.le β) hq_pow (one_div_nonneg.mpr hβ0.le)
    rwa [← Real.rpow_mul hq0.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at hr

theorem tendsto_blockSatQ_scaled (F : Finset ℤ) (hF : F.Nonempty) {β D : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hD : 0 < D) :
    Filter.Tendsto (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (1 - β) * (blockSatQ F β D N) ^ β)
      Filter.atTop (nhds (Real.exp ((1 - β) * D) - 1)) := by
  have h1q_lim : Filter.Tendsto (fun N : ℕ ↦ (1 - blockSatQ F β D N) ^ β)
      Filter.atTop (nhds 1) := by
    have h0 : (1 - (0 : ℝ)) ^ β = 1 := by simp
    have hct := (Real.continuous_rpow_const hβ0.le).continuousAt (x := 1 - (0 : ℝ)) |>.tendsto
    rw [h0] at hct
    exact hct.comp (tendsto_const_nhds.sub (tendsto_blockSatQ_zero F hF hβ0 hβ1 hD))
  refine (tendsto_const_nhds.sub h1q_lim).congr' ?_
  filter_upwards [eventually_blockSatQ_eq F hF hβ0 hβ1 hD] with N ⟨_, hsat⟩
  linarith

theorem tendsto_blockSatQ_ratio (F : Finset ℤ) (hF : F.Nonempty) {β D : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hD : 0 < D) :
    Filter.Tendsto
      (fun N : ℕ ↦ blockSatQ F β D N /
        ((Real.exp ((1 - β) * D) - 1) ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β))))
      Filter.atTop (nhds 1) := by
  let L : ℝ := Real.exp ((1 - β) * D) - 1
  have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ1) hD))
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ (((F.card : ℝ) * N) ^ (1 - β) * (blockSatQ F β D N) ^ β) ^ (1 / β) /
        L ^ (1 / β))
      Filter.atTop (nhds 1) := by
    have hnum := (Real.continuous_rpow_const (one_div_nonneg.mpr hβ0.le)).continuousAt.tendsto.comp
      (tendsto_blockSatQ_scaled F hF hβ0 hβ1 hD)
    have hdiv := hnum.div_const (L ^ (1 / β))
    rw [div_self (Real.rpow_pos_of_pos hL_pos _).ne'] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, _⟩
  have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos (Nat.cast_pos.mpr hN1)
  rw [Real.mul_rpow (Real.rpow_nonneg hFN_pos.le _) (Real.rpow_nonneg hq0.le _),
    ← Real.rpow_mul hFN_pos.le, ← Real.rpow_mul hq0.le, mul_one_div,
    mul_one_div_cancel hβ0.ne', Real.rpow_one, Real.rpow_neg hFN_pos.le]
  dsimp only [L]
  field_simp [(Real.rpow_pos_of_pos hFN_pos _).ne', (Real.rpow_pos_of_pos hL_pos _).ne']

end LimitingMomentAndSaturation

end Papers.arxiv_2609_23922
end
