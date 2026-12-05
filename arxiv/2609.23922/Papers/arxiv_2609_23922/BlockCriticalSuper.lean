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

public import Papers.arxiv_2609_23922.BlockCritical

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical and Supercritical Rényi Regimes

This module completes `\label{sec:crit}` and `\label{sec:super}` of Jae Oh Woo's paper
*"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*
(`arXiv:2609.23922`), combining the critical Shannon limit
$\Phi^{[g]}_{\alpha,1,D,h}(C)\log(1/C) \to (h\alpha-1)D$ (imported from `BlockCritical`) with
the supercritical Rényi floor and exact limit
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \to 1 - e^{-(\beta-1)D/\beta}$ for $\alpha \ge 1$ and
$\beta > 1$.

## Main declarations

* `Papers.arxiv_2609_23922.floor_le_extremalListStabilityZ_of_one_lt_beta`,
  `Papers.arxiv_2609_23922.floor_le_extremalListStability_of_one_lt_beta`:
  non-asymptotic supercritical floor $1 - e^{-(\beta-1)D/\beta}$ for every $C > 0$.
* `Papers.arxiv_2609_23922.tendsto_extremalListStabilityZ_of_one_lt_beta`,
  `Papers.arxiv_2609_23922.tendsto_extremalListStability_of_one_lt_beta`:
  exact supercritical limit $\Phi^{[g]}_{\alpha,\beta,D,h}(C) \to 1 - e^{-(\beta-1)D/\beta}$
  as $C \to 0^+$.

## Source correspondence

* `\label{sec:crit}` (via `BlockCritical`) and `\label{sec:super}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section SupercriticalRegime

private lemma realRenyiMoment_separatedBlockPMF_ge_heavy_super {h M : ℕ} (hh : 2 ≤ h)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ}
    (hB : (h * M : ℤ) < B) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α : ℝ} (hα : 1 < α) :
    (1 - q) ^ ((h : ℝ) * α) ≤
      realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  let u₀ : Sym ℤ h := Sym.replicate h (heavyBlockAtom B N)
  have htop : renyiMoment α (multisetLaw Y h) ≠ ⊤ :=
    ((renyiMoment_le_one_of_one_lt (multisetLaw Y h) hα).trans_lt ENNReal.one_lt_top).ne
  have hmult : (1 : ℝ≥0∞) ≤ (tupleMultiplicity u₀ : ℝ≥0∞) := by
    exact_mod_cast tupleMultiplicity_pos u₀
  have hprod : ((u₀ : Multiset ℤ).map Y).prod = (ENNReal.ofReal (1 - q)) ^ h := by
    have hcoe : (u₀ : Multiset ℤ) = Multiset.replicate h (heavyBlockAtom B N) := Sym.coe_replicate
    rw [hcoe, Multiset.map_replicate, Multiset.prod_replicate,
      separatedBlockPMF_apply_heavyBlockAtom hh hF hFM hB hN hq0 hq1]
  have hsingle : ENNReal.ofReal ((1 - q) ^ ((h : ℝ) * α)) ≤ (multisetLaw Y h u₀) ^ α := by
    rw [multisetLaw_apply, hprod, Real.rpow_mul (sub_nonneg.mpr hq1),
      Real.rpow_natCast (1 - q) h,
      ← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (sub_nonneg.mpr hq1) h) hα0.le,
      ENNReal.ofReal_pow (sub_nonneg.mpr hq1)]
    refine ENNReal.rpow_le_rpow ?_ hα0.le
    calc (ENNReal.ofReal (1 - q)) ^ h = 1 * (ENNReal.ofReal (1 - q)) ^ h := (one_mul _).symm
      _ ≤ (tupleMultiplicity u₀ : ℝ≥0∞) * (ENNReal.ofReal (1 - q)) ^ h :=
          mul_le_mul_of_nonneg_right hmult (by positivity)
  have hmom : ENNReal.ofReal ((1 - q) ^ ((h : ℝ) * α)) ≤ renyiMoment α (multisetLaw Y h) :=
    hsingle.trans (le_tsum (fun u : Sym ℤ h ↦ (multisetLaw Y h u) ^ α) u₀)
  have htr := ENNReal.toReal_mono htop hmom
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hq1) _),
    ← realRenyiMoment_def] at htr

private lemma renyiEntropy_separatedBlockPMF_super_le {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {β D : ℝ} (hβ : 1 < β) (hD : 0 < D) :
    let qStar := 1 - Real.exp (-((β - 1) * D / β))
    have hq0 : 0 ≤ qStar :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        have hβ0 : 0 < β := zero_lt_one.trans hβ
        have hnum : 0 ≤ (β - 1) * D / β := div_nonneg (mul_nonneg (sub_pos.mpr hβ).le hD.le)
          hβ0.le
        linarith))
    have hq1 : qStar ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    renyiEntropy β (separatedBlockPMF F hF B hN hq0 hq1) ≤ ENNReal.ofReal D := by
  intro qStar hq0 hq1
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hq_pos : 0 < qStar := by
    dsimp only [qStar]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
      (div_pos (mul_pos (sub_pos.mpr hβ) hD) hβ0)))
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  have hfin : renyiMoment β Y ≠ ⊤ := by
    rw [renyiMoment_def, ← powerSum_def]
    exact powerSum_separatedBlockPMF_ne_top hh hF hFM hB hN hq0 hq1 hβ0
  obtain ⟨hE, _⟩ := renyiEntropy_eq_ofReal_of_ne_one Y hβ0 hβ.ne' hfin
  have hP_eq : (renyiMoment β Y).toReal =
      (1 - qStar) ^ β + (F.card * N : ℝ) ^ (1 - β) * qStar ^ β := by
    have hrr : realPowerSum β Y = realRenyiMoment β Y := by
      rw [realPowerSum_def, realRenyiMoment_def, powerSum_def, renyiMoment_def]
    rw [← realRenyiMoment_def, ← hrr]
    exact realPowerSum_separatedBlockPMF hh hF hFM hB hN hq0 hq1 hβ0
  have h1q_pow : (1 - qStar) ^ β = Real.exp (-((β - 1) * D)) := by
    dsimp only [qStar]
    rw [sub_sub_cancel, ← Real.exp_mul]
    congr 1; field_simp [hβ0.ne']
  have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N :=
    mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr hN)
  have hP_gt : Real.exp (-((β - 1) * D)) < (renyiMoment β Y).toReal := by
    rw [hP_eq, h1q_pow]
    exact lt_add_of_pos_right _ (mul_pos (Real.rpow_pos_of_pos hFN_pos _)
      (Real.rpow_pos_of_pos hq_pos _))
  have hlog_ge : -((β - 1) * D) ≤ Real.log (renyiMoment β Y).toReal := by
    rw [← Real.log_exp (-((β - 1) * D))]
    exact Real.log_le_log (Real.exp_pos _) hP_gt.le
  rw [hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_neg : (1 - β)⁻¹ < 0 := inv_neg''.mpr (sub_neg.mpr hβ)
  calc (1 - β)⁻¹ * Real.log (renyiMoment β Y).toReal
      ≤ (1 - β)⁻¹ * -((β - 1) * D) := mul_le_mul_of_nonpos_left hlog_ge hinv_neg.le
    _ = D := by field_simp [(sub_ne_zero.mpr hβ.ne'.symm)]; ring

private lemma tendsto_listSidonDeficit_super {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {α q : ℝ} (hα : 1 ≤ α) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : 1 ≤ N then
        listSidonDeficit g α h (separatedBlockPMF F hF B hN hq0.le hq1.le) else 0)
      Filter.atTop (nhds 0) := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le hα with rfl | hα1
  · have hm : Filter.Tendsto (fun N : ℕ ↦
        splitShannonDeficit g h F * q ^ h / ((F.card : ℝ) ^ h * (N : ℝ) ^ (h - 1)))
        Filter.atTop (nhds 0) := by
      have hNpow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (h - 1))
          Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop (by omega : h - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun N : ℕ ↦ (F.card : ℝ) ^ h * (N : ℝ) ^ (h - 1))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (pow_pos hF_pos h) hNpow
      exact tendsto_const_nhds.div_atTop hden
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    simp only [hN1, ↓reduceDIte]
    exact (listSidonDeficit_one_separatedBlockPMF_eq_div
      hh hg hF hFM hFh1 hB hN1 hq0.le hq1.le).symm
  · have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hs_pos : 0 < (h : ℝ) * α - 1 := by nlinarith
    have h1q_pos : 0 < (1 - q) ^ ((h : ℝ) * α) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
    let C₀ : ℝ := (α - 1)⁻¹ * (splitMomentDeficit g α h F * (q / F.card) ^ ((h : ℝ) * α) /
      (1 - q) ^ ((h : ℝ) * α))
    have hub : Filter.Tendsto
        (fun N : ℕ ↦ C₀ * (N : ℝ) ^ (-((h : ℝ) * α - 1))) Filter.atTop (nhds 0) := by
      have hN0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((h : ℝ) * α - 1)))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hs_pos).comp tendsto_natCast_atTop_atTop
      simpa using hN0.const_mul C₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      simp only [hN1, ↓reduceDIte]
      rw [listSidonDeficit_def, listDeficit_def]
      exact Real.sInf_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ renyiDeficit_nonneg hα0 _ _
        (renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN1 hq0.le hq1.le hα0)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      simp only [hN1, ↓reduceDIte]
      rw [listSidonDeficit_separatedBlockPMF hh hg hF hFM hFh1 hB hN1 hq0.le hq1.le hα0 hα1.ne',
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt_of_gt hα1 hlt)]
      set M_N := realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN1 hq0.le hq1.le) h)
      set R_N := (N : ℝ) * (q / ((F.card : ℝ) * N)) ^ ((h : ℝ) * α) * splitMomentDeficit g α h F
      have hM_ge : (1 - q) ^ ((h : ℝ) * α) ≤ M_N :=
        realRenyiMoment_separatedBlockPMF_ge_heavy_super hh hF hFM hB hN1 hq0.le hq1.le hα1
      have hM_pos : 0 < M_N := h1q_pos.trans_le hM_ge
      have hR_nn : 0 ≤ R_N := by
        dsimp only [R_N]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (div_nonneg hq0.le (by positivity)) _))
          (splitMomentDeficit_nonneg g α h F)
      have hden_eq : M_N - (-1) * (N : ℝ) * (q / ((F.card : ℝ) * N)) ^ ((h : ℝ) * α) *
          splitMomentDeficit g α h F = M_N + R_N := by
        dsimp only [R_N]; ring
      rw [hden_eq]
      have hlog_eq : (1 - α)⁻¹ * Real.log (M_N / (M_N + R_N)) =
          (α - 1)⁻¹ * Real.log ((M_N + R_N) / M_N) := by
        rw [Real.log_div hM_pos.ne' (add_pos_of_pos_of_nonneg hM_pos hR_nn).ne',
          Real.log_div (add_pos_of_pos_of_nonneg hM_pos hR_nn).ne' hM_pos.ne']
        have hinv : (1 - α)⁻¹ = -(α - 1)⁻¹ := by
          rw [← inv_neg, show -(α - 1) = 1 - α by ring]
        rw [hinv]; ring
      rw [hlog_eq]
      have hlog_le : Real.log ((M_N + R_N) / M_N) ≤ R_N / M_N := by
        have h1 := Real.log_le_sub_one_of_pos
          (div_pos (add_pos_of_pos_of_nonneg hM_pos hR_nn) hM_pos)
        have h2 : (M_N + R_N) / M_N - 1 = R_N / M_N := by field_simp [hM_pos.ne']; ring
        linarith
      have hR_div_le : R_N / M_N ≤ R_N / (1 - q) ^ ((h : ℝ) * α) :=
        div_le_div_of_nonneg_left hR_nn h1q_pos hM_ge
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hR_eq : R_N = splitMomentDeficit g α h F * (q / F.card) ^ ((h : ℝ) * α) *
          (N : ℝ) ^ (-((h : ℝ) * α - 1)) := by
        dsimp only [R_N]
        have hq_div : q / ((F.card : ℝ) * N) = (q / F.card) * (N : ℝ)⁻¹ := by
          field_simp [hF_pos.ne', hN_pos.ne']
        rw [hq_div, Real.mul_rpow (div_nonneg hq0.le hF_pos.le) (inv_nonneg.mpr hN_pos.le),
          Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
        have hN_pow : (N : ℝ) * (N : ℝ) ^ (-((h : ℝ) * α)) = (N : ℝ) ^ (-((h : ℝ) * α - 1)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        calc (N : ℝ) * ((q / F.card) ^ ((h : ℝ) * α) * (N : ℝ) ^ (-((h : ℝ) * α))) *
              splitMomentDeficit g α h F
            = splitMomentDeficit g α h F * (q / F.card) ^ ((h : ℝ) * α) *
                ((N : ℝ) * (N : ℝ) ^ (-((h : ℝ) * α))) := by ring
          _ = _ := by rw [hN_pow]
      have hm1 := mul_le_mul_of_nonneg_left (hlog_le.trans hR_div_le)
        (inv_nonneg.mpr (sub_pos.mpr hα1).le)
      refine hm1.trans_eq ?_
      rw [hR_eq]
      dsimp only [C₀]; ring

/-- Non-asymptotic supercritical floor over `ℤ`: for `h ≥ 2`, `g ≥ 1`, `α ≥ 1`, `β > 1`,
`D > 0`, and every `C > 0`,
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \ge 1 - e^{-(\beta-1)D/\beta}$. -/
theorem floor_le_extremalListStabilityZ_of_one_lt_beta {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) {C : ℝ} (hC : 0 < C) :
    1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStabilityZ g α β D h C := by
  let qStar : ℝ := 1 - Real.exp (-((β - 1) * D / β))
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hq0 : 0 < qStar := by
    dsimp only [qStar]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
      (div_pos (mul_pos (sub_pos.mpr hβ) hD) hβ0)))
  have hq1 : qStar < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hγ_lim : Filter.Tendsto (fun i ↦ blockDeletionFrac h g (Int.boseChowlaSeq h i) * qStar)
      Filter.atTop (nhds qStar) := by
    have hfrac : Filter.Tendsto (fun i ↦ blockDeletionFrac h g (Int.boseChowlaSeq h i))
        Filter.atTop (nhds 1) := by
      simpa [blockDeletionFrac_def] using
        tendsto_const_nhds.sub (tendsto_maxSidonSubcard_div_card_boseChowlaSeq hh hg)
    simpa using hfrac.mul_const qStar
  have hpick : ∀ᶠ i in Filter.atTop,
      1 ≤ (Int.boseChowlaSeq h i).card ∧
      0 < blockDeletionFrac h g (Int.boseChowlaSeq h i) ∧
      a < blockDeletionFrac h g (Int.boseChowlaSeq h i) * qStar := by
    filter_upwards [(Int.tendsto_card_boseChowlaSeq hh).eventually (Filter.eventually_ge_atTop 1),
      (hγ_lim.eventually (Ioi_mem_nhds ha)),
      (hγ_lim.eventually (Ioi_mem_nhds hq0))] with i hi1 hi2 hi3
    exact ⟨hi1, pos_of_mul_pos_left hi3 hq0.le, hi2⟩
  obtain ⟨i, hi_card, hγ_pos, hγq⟩ := hpick.exists
  let F : Finset ℤ := Int.boseChowlaSeq h i
  have hF : F.Nonempty := Finset.card_pos.mp hi_card
  obtain ⟨M, _, hFM⟩ := Int.mem_boseChowlaSeq_Icc hh i
  have hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1 :=
    Int.isAddSidonOfOrder_boseChowlaSeq hh i
  let B : ℤ := (h * M : ℤ) + 1
  have hB : (h * M : ℤ) < B := by linarith
  have hdef_lim := tendsto_listSidonDeficit_super hh hg hF hFM hFh1 hB hα hq0 hq1
  obtain ⟨N, hN1, hdef_le⟩ :=
    (Filter.eventually_ge_atTop 1 |>.and (hdef_lim.eventually (Iio_mem_nhds hC))).exists
  let Y := separatedBlockPMF F hF B hN1 hq0.le hq1.le
  have hdef_le' : listSidonDeficit g α h Y ≤ C := by
    have hlt : listSidonDeficit g α h Y < C := by simpa [hN1, Y] using hdef_le
    exact hlt.le
  have hwd : RenyiDeficitWellDefined α h Y :=
    renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN1 hq0.le hq1.le hα0
  have hbud : renyiEntropy β Y ≤ ENNReal.ofReal D :=
    renyiEntropy_separatedBlockPMF_super_le hh hF hFM hB hN1 hβ hD
  have hstab : sidonDeletionCost g h Y ≤ extremalListStabilityZ g α β D h C := by
    rw [extremalListStabilityZ_def]
    exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      ⟨Y, hwd, hdef_le', hbud, rfl⟩
  have hcost : sidonDeletionCost g h Y = blockDeletionFrac h g F * qStar := by
    rw [sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac hh hg hF hFM hFh1 hB
      hN1 hq0.le hq1.le]
    ring
  exact hγq.le.trans (hcost ▸ hstab)

/-- Non-asymptotic supercritical floor over all abelian groups: for `h ≥ 2`, `g ≥ 1`, `α ≥ 1`,
`β > 1`, `D > 0`, and every `C > 0`,
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \ge 1 - e^{-(\beta-1)D/\beta}$. -/
theorem floor_le_extremalListStability_of_one_lt_beta {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) {C : ℝ} (hC : 0 < C) :
    1 - Real.exp (-((β - 1) * D / β)) ≤ extremalListStability g α β D h C :=
  (floor_le_extremalListStabilityZ_of_one_lt_beta hh hg hα hβ hD hC).trans
    (extremalListStabilityZ_le_extremalListStability g α β D h C)

/-- Exact supercritical limit over all abelian groups:
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \to 1 - e^{-(\beta-1)D/\beta}$ as $C \to 0^+$. -/
theorem tendsto_extremalListStability_of_one_lt_beta {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) :
    Filter.Tendsto (extremalListStability g α β D h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) := by
  let qStar : ℝ := 1 - Real.exp (-((β - 1) * D / β))
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_extremalListStability_le_of_one_lt_beta hh hα hβ hD.le
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hs : 0 < (h : ℝ) * α - 1 := by nlinarith
  let θ₄ : ℝ := min 1 ((β - 1) / ((h : ℝ) * α - 1))
  have hθ₄_pos : 0 < θ₄ := lt_min zero_lt_one (div_pos (sub_pos.mpr hβ) hs)
  have hub_lim : Filter.Tendsto (fun C : ℝ ↦ qStar + c * C ^ θ₄)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds qStar) := by
    have hpow0 : Filter.Tendsto (fun C : ℝ ↦ C ^ θ₄) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : (0 : ℝ) ^ θ₄ = 0 := Real.zero_rpow hθ₄_pos.ne'
      have hct := (Real.continuous_rpow_const hθ₄_pos.le).continuousAt (x := 0) |>.tendsto
      rw [h0] at hct
      exact hct.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hpow0.const_mul c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    exact floor_le_extremalListStability_of_one_lt_beta hh hg hα hβ hD hC
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with C hC
    exact hc hC.1.le hC.2.le hg

/-- Exact supercritical limit over `ℤ`:
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \to 1 - e^{-(\beta-1)D/\beta}$ as $C \to 0^+$. -/
theorem tendsto_extremalListStabilityZ_of_one_lt_beta {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD : 0 < D) :
    Filter.Tendsto (extremalListStabilityZ g α β D h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-((β - 1) * D / β)))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_extremalListStability_of_one_lt_beta hh hg hα hβ hD) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with C (hC : 0 < C)
    exact floor_le_extremalListStabilityZ_of_one_lt_beta hh hg hα hβ hD hC
  · exact Eventually.of_forall fun C ↦ extremalListStabilityZ_le_extremalListStability g α β D h C

end SupercriticalRegime

end Papers.arxiv_2609_23922
end
