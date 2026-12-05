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

public import Papers.arxiv_2609_23922.BlockSubcriticalMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subcritical Lower Bounds: Deficit Asymptotics, Monotonicity Selection, and Unified Bound

This module completes `\label{sec:subcrit}` and `\label{sec:supcrit}` of Jae Oh Woo's paper
*"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*
leading asymptotic for $\Delta^{[g]}_{\alpha,h}(Y^{(q_N)}_{F,N})$), Step 4 (discrete $C$-selection
via $C_{N+1}/C_N \to 1$ yielding the $\Omega(C^{(1-\beta)/(h\alpha-\beta)})$ lower bound for
$h\alpha > 1$), and the unified subcritical lower bound with exponent $\Theta_h(\alpha, \beta)$.

## Main declarations

* `Papers.arxiv_2609_23922.tendsto_listSidonDeficit_blockSatQ_div_rpow`:
  Step 3 exact leading asymptotic for $\Delta^{[g]}_{\alpha,h}(Y^{(q_N)}_{F,N})$.
* `Papers.arxiv_2609_23922.exists_pos_le_extremalListStabilityZ_of_mul_gt_one_lt_one`,
  `Papers.arxiv_2609_23922.exists_pos_le_extremalListStability_of_mul_gt_one_lt_one`:
  subcritical lower bound $\Omega(C^{(1-\beta)/(h\alpha-\beta)})$ when $h\alpha > 1$,
  $0 < \beta < 1$, $\beta \le \alpha$.
* `Papers.arxiv_2609_23922.exists_pos_le_extremalListStabilityZ_rpow_phaseExponent`,
  `Papers.arxiv_2609_23922.exists_pos_le_extremalListStability_rpow_phaseExponent`:
  unified subcritical lower bound $\Omega(C^{\Theta_h(\alpha,\beta)})$ across both regimes.

## Source correspondence

* `\label{sec:subcrit}`, `\label{sec:supcrit}` (Steps 3–4 of `\label{prop:lower2}`),
  `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section SubcriticalLowerBounds

private lemma tendsto_log_one_add_div_subcrit :
    Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  simpa [Real.log_one, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero

/-- Step 3 of `\label{prop:lower2}`: along the budget-saturated sequence `blockSatQ F β D`, the
$g$-list Sidon deficit satisfies
$\Delta^{[g]}_{\alpha,h}(Y^{(q_N)}_{F,N}) \sim c' N^{-(h\alpha-\beta)/\beta}$ for an explicit
constant $c' > 0$. -/
theorem tendsto_listSidonDeficit_blockSatQ_div_rpow {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hFnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hhα : 1 < (h : ℝ) * α)
    (hD : 0 < D) :
    ∃ c' > 0, Filter.Tendsto
      (fun N : ℕ ↦
        (if hN : 1 ≤ N then
          listSidonDeficit g α h (blockWeightPMF F hF B hN (blockSatQ F β D N))
        else 0) /
        (c' * (N : ℝ) ^ (-(((h : ℝ) * α - β) / β))))
      Filter.atTop (nhds 1) := by
  have hα0 : 0 < α := hβ0.trans_le hβα
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  let L : ℝ := Real.exp ((1 - β) * D) - 1
  have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ1) hD))
  have hq_rat := tendsto_blockSatQ_ratio F hF hβ0 hβ1 hD
  let r_fn : ℕ → ℝ := fun N ↦ blockSatQ F β D N /
    (L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β)))
  have hr_lim : Filter.Tendsto r_fn Filter.atTop (nhds 1) := hq_rat
  rcases eq_or_ne α 1 with rfl | hα1
  · have hsplit_pos : 0 < splitShannonDeficit g h F :=
      (splitShannonDeficit_pos_iff hg h F).mpr hFnot
    let c' : ℝ := splitShannonDeficit g h F * (L / F.card) ^ ((h : ℝ) / β)
    have hc'_pos : 0 < c' := mul_pos hsplit_pos (Real.rpow_pos_of_pos (div_pos hL_pos hF_pos) _)
    refine ⟨c', hc'_pos, ?_⟩
    have hr_pow : Filter.Tendsto (fun N : ℕ ↦ (r_fn N) ^ h) Filter.atTop (nhds 1) := by
      simpa using hr_lim.pow h
    refine hr_pow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos hN_pos
    simp only [hN1, ↓reduceDIte]
    rw [blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le,
      listSidonDeficit_one_separatedBlockPMF_eq_div hh hg hF hFM hFh1 hB hN1 hq0.le hq1.le]
    have hq_eq : blockSatQ F β D N =
        r_fn N * L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β)) := by
      dsimp only [r_fn]
      field_simp [(Real.rpow_pos_of_pos hL_pos _).ne',
        (Real.rpow_pos_of_pos hFN_pos _).ne']
    have hpow_q : (blockSatQ F β D N) ^ h = (r_fn N) ^ h *
        L ^ ((h : ℝ) / β) * ((F.card : ℝ) * N) ^ (-((h : ℝ) * (1 - β) / β)) := by
      rw [hq_eq, mul_pow, mul_pow, ← Real.rpow_natCast (L ^ (1 / β)),
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast (((F.card : ℝ) * N) ^ _),
        ← Real.rpow_mul hFN_pos.le]
      congr 2 <;> [congr 1; congr 1] <;> ring
    have hFN_split : ((F.card : ℝ) * N) ^ (-((h : ℝ) * (1 - β) / β)) =
        (F.card : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) *
          (N : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) := by
      rw [← Real.mul_rpow hF_pos.le hN_pos.le]
    have hL_div : (L / (F.card : ℝ)) ^ ((h : ℝ) / β) =
        L ^ ((h : ℝ) / β) / (F.card : ℝ) ^ ((h : ℝ) / β) :=
      Real.div_rpow hL_pos.le hF_pos.le ((h : ℝ) / β)
    have hF_exp : (F.card : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) / (F.card : ℝ) ^ h =
        ((F.card : ℝ) ^ ((h : ℝ) / β))⁻¹ := by
      rw [← Real.rpow_natCast (F.card : ℝ) h, ← Real.rpow_sub hF_pos,
        ← Real.rpow_neg hF_pos.le]
      congr 1; field_simp [hβ0.ne']; ring
    have hN_exp : (N : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) / (N : ℝ) ^ (h - 1) =
        (N : ℝ) ^ (-(((h : ℝ) * 1 - β) / β)) := by
      rw [← Real.rpow_natCast (N : ℝ) (h - 1), Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one,
        ← Real.rpow_sub hN_pos]
      congr 1; field_simp [hβ0.ne']; ring
    rw [hpow_q, hFN_split]
    dsimp only [c']
    rw [hL_div]
    refine Eq.symm ?_
    calc splitShannonDeficit g h F *
          ((r_fn N) ^ h * L ^ ((h : ℝ) / β) *
            ((F.card : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) *
              (N : ℝ) ^ (-((h : ℝ) * (1 - β) / β)))) /
          ((F.card : ℝ) ^ h * (N : ℝ) ^ (h - 1)) /
          (splitShannonDeficit g h F * (L ^ ((h : ℝ) / β) / (F.card : ℝ) ^ ((h : ℝ) / β)) *
            (N : ℝ) ^ (-(((h : ℝ) * 1 - β) / β)))
        = (r_fn N) ^ h * (splitShannonDeficit g h F / splitShannonDeficit g h F) *
            (L ^ ((h : ℝ) / β) / L ^ ((h : ℝ) / β)) *
            (((F.card : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) / (F.card : ℝ) ^ h) *
              (F.card : ℝ) ^ ((h : ℝ) / β)) *
            (((N : ℝ) ^ (-((h : ℝ) * (1 - β) / β)) / (N : ℝ) ^ (h - 1)) /
              (N : ℝ) ^ (-(((h : ℝ) * 1 - β) / β))) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ = (r_fn N) ^ h := by
          rw [div_self hsplit_pos.ne', div_self (Real.rpow_pos_of_pos hL_pos _).ne', hF_exp,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hF_pos _).ne', hN_exp,
            div_self (Real.rpow_pos_of_pos hN_pos _).ne', mul_one, mul_one, mul_one, mul_one]
  · have hsplit_pos : 0 < splitMomentDeficit g α h F :=
      (splitMomentDeficit_pos_iff hg hα0 hα1 h F).mpr hFnot
    let M_lim : ℝ := blockLimMoment α β D h
    have hM_lim_pos : 0 < M_lim := blockLimMoment_pos α hβ1 hD.le h
    have habs_pos : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα1.symm)
    let c' : ℝ := (splitMomentDeficit g α h F / (|1 - α| * M_lim)) *
      (L / F.card) ^ ((h : ℝ) * α / β)
    have hc'_pos : 0 < c' := by positivity
    refine ⟨c', hc'_pos, ?_⟩
    let M_fn : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
      realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN (blockSatQ F β D N)) h)
      else 1
    have hM_lim : Filter.Tendsto M_fn Filter.atTop (nhds M_lim) := by
      have ht := tendsto_realRenyiMoment_blockSatQ hh hF hFM hB hβ0 hβ1 hβα hD
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      dsimp only [M_fn]; simp only [hN1, ↓reduceDIte]
    let ς : ℝ := if α < 1 then 1 else -1
    let R_fn : ℕ → ℝ := fun N ↦ (N : ℝ) * (blockSatQ F β D N / ((F.card : ℝ) * N)) ^
      ((h : ℝ) * α) * splitMomentDeficit g α h F
    have hR_rat : Filter.Tendsto
        (fun N : ℕ ↦ R_fn N / (splitMomentDeficit g α h F *
          (L / F.card) ^ ((h : ℝ) * α / β) * (N : ℝ) ^ (-(((h : ℝ) * α - β) / β))))
        Filter.atTop (nhds 1) := by
      have hr_pow : Filter.Tendsto (fun N : ℕ ↦ (r_fn N) ^ ((h : ℝ) * α))
          Filter.atTop (nhds 1) := by
        have hct := (Real.continuous_rpow_const (by positivity : 0 ≤ (h : ℝ) * α)).continuousAt
          (x := 1) |>.tendsto
        rw [Real.one_rpow] at hct
        exact hct.comp hr_lim
      refine hr_pow.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, _⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos hN_pos
      have hr_nn : 0 ≤ r_fn N := by dsimp only [r_fn]; positivity
      have hq_div : blockSatQ F β D N / ((F.card : ℝ) * N) =
          r_fn N * (L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-1 / β)) := by
        dsimp only [r_fn]
        have h1 : ((F.card : ℝ) * N) ^ (-((1 - β) / β)) / ((F.card : ℝ) * N) =
            ((F.card : ℝ) * N) ^ (-1 / β) := by
          conv_lhs => arg 2; rw [← Real.rpow_one ((F.card : ℝ) * N)]
          rw [← Real.rpow_sub hFN_pos]; congr 1; field_simp [hβ0.ne']; ring
        calc blockSatQ F β D N / ((F.card : ℝ) * N)
            = (blockSatQ F β D N / (L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β)))) *
                (L ^ (1 / β) * (((F.card : ℝ) * N) ^ (-((1 - β) / β)) / ((F.card : ℝ) * N))) := by
              field_simp [(Real.rpow_pos_of_pos hL_pos _).ne',
                (Real.rpow_pos_of_pos hFN_pos _).ne']
          _ = _ := by rw [h1]
      dsimp only [R_fn]
      rw [hq_div, Real.mul_rpow hr_nn (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hFN_pos.le _),
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hFN_pos.le,
        Real.div_rpow hL_pos.le hF_pos.le, Real.mul_rpow hF_pos.le hN_pos.le]
      have hL_e : (1 / β) * ((h : ℝ) * α) = (h : ℝ) * α / β := by ring
      have hFN_e : (-1 / β) * ((h : ℝ) * α) = -((h : ℝ) * α / β) := by ring
      rw [hL_e, hFN_e, Real.rpow_neg hF_pos.le, Real.rpow_neg hN_pos.le]
      have hN_pow : (N : ℝ) * ((N : ℝ) ^ ((h : ℝ) * α / β))⁻¹ =
          (N : ℝ) ^ (-(((h : ℝ) * α - β) / β)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
        congr 1; field_simp [hβ0.ne']; ring
      refine Eq.symm ?_
      calc (N : ℝ) * ((r_fn N) ^ ((h : ℝ) * α) * (L ^ ((h : ℝ) * α / β) *
              (((F.card : ℝ) ^ ((h : ℝ) * α / β))⁻¹ * ((N : ℝ) ^ ((h : ℝ) * α / β))⁻¹))) *
            splitMomentDeficit g α h F /
            (splitMomentDeficit g α h F * (L ^ ((h : ℝ) * α / β) /
              (F.card : ℝ) ^ ((h : ℝ) * α / β)) * (N : ℝ) ^ (-(((h : ℝ) * α - β) / β)))
          = (r_fn N) ^ ((h : ℝ) * α) *
              (splitMomentDeficit g α h F / splitMomentDeficit g α h F) *
              (L ^ ((h : ℝ) * α / β) / L ^ ((h : ℝ) * α / β)) *
              (((F.card : ℝ) ^ ((h : ℝ) * α / β))⁻¹ * (F.card : ℝ) ^ ((h : ℝ) * α / β)) *
              (((N : ℝ) * ((N : ℝ) ^ ((h : ℝ) * α / β))⁻¹) /
                (N : ℝ) ^ (-(((h : ℝ) * α - β) / β))) := by
            simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
        _ = (r_fn N) ^ ((h : ℝ) * α) := by
            rw [div_self hsplit_pos.ne', div_self (Real.rpow_pos_of_pos hL_pos _).ne',
              inv_mul_cancel₀ (Real.rpow_pos_of_pos hF_pos _).ne', hN_pow,
              div_self (Real.rpow_pos_of_pos hN_pos _).ne', mul_one, mul_one, mul_one, mul_one]
    have hR_lim : Filter.Tendsto R_fn Filter.atTop (nhds 0) := by
      have hexp_pos : 0 < ((h : ℝ) * α - β) / β := div_pos (by linarith) hβ0
      have hN0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(((h : ℝ) * α - β) / β)))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
      have hm := hR_rat.mul (hN0.const_mul (splitMomentDeficit g α h F *
        (L / F.card) ^ ((h : ℝ) * α / β)))
      rw [mul_zero, one_mul] at hm
      refine hm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hden_pos : 0 < splitMomentDeficit g α h F * (L / F.card) ^ ((h : ℝ) * α / β) *
          (N : ℝ) ^ (-(((h : ℝ) * α - β) / β)) := by positivity
      exact div_mul_cancel₀ _ hden_pos.ne'
    let u_fn : ℕ → ℝ := fun N ↦ -ς * R_fn N / M_fn N
    have hu_lim : Filter.Tendsto u_fn Filter.atTop (nhds 0) := by
      have hm := (hR_lim.const_mul (-ς)).div hM_lim hM_lim_pos.ne'
      rw [mul_zero, zero_div] at hm
      exact hm.congr fun _ ↦ rfl
    have hu_ne : ∀ᶠ N : ℕ in Filter.atTop, u_fn N ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hM_lim.eventually (Ioi_mem_nhds (half_lt_self hM_lim_pos))] with N hN1 hM
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hq0 : 0 < blockSatQ F β D N := (blockSatQ_mem_Ioo F β D N).1
      have hR_pos : 0 < R_fn N := by dsimp only [R_fn]; positivity
      have hς_ne : ς ≠ 0 := by dsimp only [ς]; split_ifs <;> norm_num
      dsimp only [u_fn]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hς_ne) hR_pos.ne')
        (lt_trans (half_pos hM_lim_pos) hM).ne'
    have hlog_u : Filter.Tendsto (fun N : ℕ ↦ Real.log (1 + u_fn N) / u_fn N)
        Filter.atTop (nhds 1) :=
      tendsto_log_one_add_div_subcrit.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_ne⟩)
    have hmain :=
      (hlog_u.mul ((tendsto_const_nhds (x := M_lim)).div hM_lim hM_lim_pos.ne')).mul hR_rat
    rw [div_self hM_lim_pos.ne', mul_one, mul_one] at hmain
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      hM_lim.eventually (Ioi_mem_nhds (half_lt_self hM_lim_pos))] with N hN1 hM
    rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hM_pos : 0 < M_fn N := (half_pos hM_lim_pos).trans hM
    have hq_pos : 0 < blockSatQ F β D N := hq0
    have hR_pos : 0 < R_fn N := by dsimp only [R_fn]; positivity
    have hM_eq : realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN1 hq0.le hq1.le) h) =
        M_fn N := by
      dsimp only [M_fn]; simp only [hN1, ↓reduceDIte]
      rw [blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le]
    have hden_pos : 0 < M_fn N - ς * R_fn N := by
      have hdp := listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB hN1
        hq0.le hq1.le hα0 hα1
      rw [← blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le] at hdp
      have heq : realRenyiMoment α
            (multisetLaw (blockWeightPMF F hF B hN1 (blockSatQ F β D N)) h) -
          (if α < 1 then 1 else -1) * (N : ℝ) *
            (blockSatQ F β D N / ((F.card : ℝ) * N)) ^ ((h : ℝ) * α) *
            splitMomentDeficit g α h F = M_fn N - ς * R_fn N := by
        dsimp only [M_fn, ς, R_fn]; simp only [hN1, ↓reduceDIte]; ring
      linarith
    have h1u_eq : 1 + u_fn N = (M_fn N - ς * R_fn N) / M_fn N := by
      dsimp only [u_fn]; field_simp [hM_pos.ne']; ring
    have hlog_eq : Real.log (M_fn N / (M_fn N - ς * R_fn N)) = -Real.log (1 + u_fn N) := by
      rw [h1u_eq, Real.log_div hM_pos.ne' hden_pos.ne',
        Real.log_div hden_pos.ne' hM_pos.ne']
      ring
    have hinv_sign : (1 - α)⁻¹ * ς = |1 - α|⁻¹ := by
      dsimp only [ς]
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hlt), abs_of_pos (sub_pos.mpr hlt),
          mul_one]
      · rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (not_lt_of_gt hgt hn),
          abs_of_neg (sub_neg.mpr hgt), mul_neg_one, ← inv_neg]
    simp only [hN1, ↓reduceDIte]
    rw [blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le,
      listSidonDeficit_separatedBlockPMF hh hg hF hFM hFh1 hB hN1 hq0.le hq1.le hα0 hα1,
      hM_eq,
      show M_fn N - (if α < 1 then 1 else -1) * (N : ℝ) *
        (blockSatQ F β D N / ((F.card : ℝ) * N)) ^ ((h : ℝ) * α) *
        splitMomentDeficit g α h F = M_fn N - ς * R_fn N by dsimp only [ς, R_fn]; ring,
      hlog_eq]
    have hprod_u : -u_fn N = ς * R_fn N / M_fn N := by dsimp only [u_fn]; ring
    set Llog : ℝ := Real.log (1 + u_fn N)
    set Qden : ℝ := splitMomentDeficit g α h F * (L / F.card) ^ ((h : ℝ) * α / β) *
      (N : ℝ) ^ (-(((h : ℝ) * α - β) / β))
    have hQden_pos : 0 < Qden := by positivity
    have hc'_eq : c' * (N : ℝ) ^ (-(((h : ℝ) * α - β) / β)) =
        (|1 - α| * M_lim)⁻¹ * Qden := by
      dsimp only [c', Qden]; ring
    rw [hc'_eq]
    have hu_ne_N : u_fn N ≠ 0 := by
      have hς_ne : ς ≠ 0 := by dsimp only [ς]; split_ifs <;> norm_num
      dsimp only [u_fn]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hς_ne) hR_pos.ne') hM_pos.ne'
    calc (Llog / u_fn N * (M_lim / M_fn N)) * (R_fn N / Qden)
        = (Llog / (-u_fn N) * (M_lim / M_fn N)) * (-(R_fn N / Qden)) := by
          field_simp [hu_ne_N, hM_pos.ne', hQden_pos.ne']
      _ = (Llog / (ς * R_fn N / M_fn N) * (M_lim / M_fn N)) * (-(R_fn N / Qden)) := by
          rw [hprod_u]
      _ = ((|1 - α|⁻¹ * ς⁻¹) * (|1 - α| * M_lim) * (-Llog)) / Qden := by
          have hς_ne : ς ≠ 0 := by dsimp only [ς]; split_ifs <;> norm_num
          field_simp [hς_ne, hR_pos.ne', hM_pos.ne', hQden_pos.ne', habs_pos.ne',
            hM_lim_pos.ne']
      _ = (1 - α)⁻¹ * -Llog / ((|1 - α| * M_lim)⁻¹ * Qden) := by
          have hς_inv : |1 - α|⁻¹ * ς = (1 - α)⁻¹ := by
            have hς2 : ς * ς = 1 := by dsimp only [ς]; split_ifs <;> norm_num
            rw [← hinv_sign]; linear_combination (1 - α)⁻¹ * hς2
          have hς_inv2 : |1 - α|⁻¹ * ς⁻¹ = (1 - α)⁻¹ := by
            have hς_eq : ς⁻¹ = ς := by dsimp only [ς]; split_ifs <;> norm_num
            rw [hς_eq, hς_inv]
          rw [hς_inv2]
          field_simp [habs_pos.ne', hM_lim_pos.ne', hQden_pos.ne']

/-- Subcritical lower bound over `ℤ` in the balance regime $h\alpha > 1$, $0 < \beta < 1$,
$\beta \le \alpha$:
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \ge c_1 C^{(1-\beta)/(h\alpha-\beta)}$
for all small $C > 0$. -/
theorem exists_pos_le_extremalListStabilityZ_of_mul_gt_one_lt_one {h g : ℕ} (hh : 2 ≤ h)
    (hg : 1 ≤ g) {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hhα : 1 < (h : ℝ) * α) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ ((1 - β) / ((h : ℝ) * α - β)) ≤ extremalListStabilityZ g α β D h C := by
  obtain ⟨F, M, hF, hFM, hFh1, hFnot⟩ := exists_finite_block_boseChowla hh hg
  let B : ℤ := (h * M : ℤ) + 1
  have hB : (h * M : ℤ) < B := by linarith
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hα0 : 0 < α := hβ0.trans_le hβα
  let γ : ℝ := blockDeletionFrac h g F
  have hγ_pos : 0 < γ := (blockDeletionFrac_pos_iff_not_isAddSidonOfOrder hg hF).mpr hFnot
  let C_fn : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
    listSidonDeficit g α h (blockWeightPMF F hF B hN (blockSatQ F β D N)) else 0
  obtain ⟨c', hc'_pos, hC_rat⟩ :=
    tendsto_listSidonDeficit_blockSatQ_div_rpow hh hg hF hFM hFh1 hFnot hB hβ0 hβ1 hβα hhα hD
  let θ' : ℝ := ((h : ℝ) * α - β) / β
  have hθ'_pos : 0 < θ' := div_pos (by linarith) hβ0
  let θ : ℝ := (1 - β) / ((h : ℝ) * α - β)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hβ1) (by linarith)
  let b_fn : ℕ → ℝ := fun N ↦ c' * (N : ℝ) ^ (-θ')
  have hb_lim0 : Filter.Tendsto b_fn Filter.atTop (nhds 0) := by
    have hN0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-θ')) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hθ'_pos).comp tendsto_natCast_atTop_atTop
    simpa [b_fn] using hN0.const_mul c'
  have hC_lim0 : Filter.Tendsto C_fn Filter.atTop (nhds 0) := by
    have hm := hC_rat.mul hb_lim0
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    exact div_mul_cancel₀ _ hb_pos.ne'
  have hC_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < C_fn N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hC_rat.eventually (Ioi_mem_nhds zero_lt_one)]
      with N hN1 hrat
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    exact (div_pos_iff_of_pos_right hb_pos).mp hrat
  have hC_succ : Filter.Tendsto (fun N : ℕ ↦ C_fn (N + 1) / C_fn N) Filter.atTop (nhds 1) := by
    have hb_succ : Filter.Tendsto (fun N : ℕ ↦ b_fn (N + 1) / b_fn N) Filter.atTop (nhds 1) := by
      have hNr : Filter.Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) / N) ^ (-θ'))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
          have ha := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          rwa [add_zero] at ha
        have hct : ContinuousAt (fun x : ℝ ↦ x ^ (-θ')) 1 :=
          continuousAt_id.rpow_const (Or.inl one_ne_zero)
        have hct' := hct.tendsto
        rw [Real.one_rpow] at hct'
        refine (hct'.comp h1).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
        dsimp only [Function.comp_def]
        congr 1; push_cast; field_simp [hN_ne]
      refine hNr.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      dsimp only [b_fn]
      rw [Real.div_rpow hN1_pos.le hN_pos.le]
      field_simp [hc'_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
    have hcomb := ((hC_rat.comp (tendsto_add_atTop_nat 1)).div hC_rat one_ne_zero).mul hb_succ
    rw [div_one, mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hC_pos,
      ((tendsto_add_atTop_nat 1).eventually hC_pos)] with N hN1 hCN _
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    have hb1_pos : 0 < b_fn (N + 1) := by dsimp only [b_fn]; positivity
    change (C_fn (N + 1) / b_fn (N + 1)) / (C_fn N / b_fn N) * (b_fn (N + 1) / b_fn N) =
      C_fn (N + 1) / C_fn N
    field_simp [hb_pos.ne', hb1_pos.ne', hCN.ne']
  let L : ℝ := Real.exp ((1 - β) * D) - 1
  have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ1) hD))
  let cq : ℝ := (L / (F.card : ℝ) ^ (1 - β)) ^ (1 / β)
  have hcq_pos : 0 < cq := Real.rpow_pos_of_pos (div_pos hL_pos (Real.rpow_pos_of_pos hF_pos _)) _
  let κ : ℝ := γ * cq / c' ^ θ
  have hκ_pos : 0 < κ := by positivity
  have hq_cq : Filter.Tendsto
      (fun N : ℕ ↦ blockSatQ F β D N / (cq * (N : ℝ) ^ (-((1 - β) / β))))
      Filter.atTop (nhds 1) := by
    refine (tendsto_blockSatQ_ratio F hF hβ0 hβ1 hD).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hden_eq : L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β)) =
        cq * (N : ℝ) ^ (-((1 - β) / β)) := by
      dsimp only [cq]
      rw [Real.div_rpow hL_pos.le (Real.rpow_nonneg hF_pos.le _),
        ← Real.rpow_mul hF_pos.le, Real.mul_rpow hF_pos.le hN_pos.le,
        Real.rpow_neg hF_pos.le, show (1 - β) * (1 / β) = (1 - β) / β by ring]
      simp only [div_eq_mul_inv]; ring
    rw [hden_eq]
  have hcost_rat : Filter.Tendsto (fun N : ℕ ↦ (γ * blockSatQ F β D N) / (C_fn N) ^ θ)
      Filter.atTop (nhds κ) := by
    have hC_pow : Filter.Tendsto (fun N : ℕ ↦ (C_fn N / b_fn N) ^ θ) Filter.atTop (nhds 1) := by
      have hct := (Real.continuous_rpow_const hθ_pos.le).continuousAt (x := 1) |>.tendsto
      rw [Real.one_rpow] at hct
      exact hct.comp hC_rat
    have hm := (hq_cq.div hC_pow one_ne_zero).const_mul κ
    rw [div_one, mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hC_pos] with N hN1 hCN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    have hb_rpow : (b_fn N) ^ θ = c' ^ θ * (N : ℝ) ^ (-((1 - β) / β)) := by
      dsimp only [b_fn]
      rw [Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
      congr 2; dsimp only [θ', θ]; field_simp [(by linarith : (h : ℝ) * α - β ≠ 0), hβ0.ne']
    change κ * ((blockSatQ F β D N / (cq * (N : ℝ) ^ (-((1 - β) / β)))) /
      (C_fn N / b_fn N) ^ θ) = (γ * blockSatQ F β D N) / (C_fn N) ^ θ
    rw [Real.div_rpow hCN.le hb_pos.le, hb_rpow]
    dsimp only [κ]
    field_simp [hc'_pos.ne', hcq_pos.ne', (Real.rpow_pos_of_pos hCN _).ne',
      (Real.rpow_pos_of_pos hN_pos _).ne']
  have hgood : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧
      0 < C_fn N ∧
      1 / 2 ≤ C_fn (N + 1) / C_fn N ∧
      (∀ (hN : 1 ≤ N), renyiEntropy β (blockWeightPMF F hF B hN (blockSatQ F β D N)) ≤
        ENNReal.ofReal D) ∧
      κ / 2 ≤ (γ * blockSatQ F β D N) / (C_fn N) ^ θ := by
    filter_upwards [Filter.eventually_ge_atTop 1, hC_pos,
      hC_succ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_renyiEntropy_blockSatQ_le hh hF hFM hB hβ0 hβ1 hD,
      hcost_rat.eventually (Ioi_mem_nhds (half_lt_self hκ_pos))] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3.le, h4, h5.le⟩
  rw [Filter.eventually_atTop] at hgood
  obtain ⟨N₀, hN₀⟩ := hgood
  have hN₀_spec := hN₀ N₀ le_rfl
  let c₁ : ℝ := (κ / 2) * (1 / 2 : ℝ) ^ θ
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, C_fn N₀, hN₀_spec.2.1, fun C hC ↦ ?_⟩
  rcases Set.mem_Ioo.mp hC with ⟨hC0, hC_lt⟩
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ C_fn n ≤ C := by
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (hC_lim0.eventually (Iic_mem_nhds hC0))
    exact ⟨max N₀ M₁, le_max_left _ _, hM₁ _ (le_max_right _ _)⟩
  classical
  let N : ℕ := Nat.find hex
  have hN_spec := Nat.find_spec hex
  have hN_ge : N₀ ≤ N := hN_spec.1
  have hCN_le : C_fn N ≤ C := hN_spec.2
  have hN_gt : N₀ < N := by
    refine lt_of_le_of_ne hN_ge fun heq ↦ ?_
    rw [← heq] at hCN_le; linarith
  have hNm1_ge : N₀ ≤ N - 1 := by omega
  have hC_lt_pred : C < C_fn (N - 1) := by
    by_contra hle; exact Nat.find_min hex (by omega) ⟨hNm1_ge, not_lt.mp hle⟩
  obtain ⟨hN1, hCN_pos, _, hbud, hrat⟩ := hN₀ N hN_ge
  obtain ⟨_, hCNm1_pos, hrat_m1, _, _⟩ := hN₀ (N - 1) hNm1_ge
  rw [show (N - 1) + 1 = N by omega] at hrat_m1
  have hC_half : C / 2 ≤ C_fn N := by
    have hle := (le_div_iff₀ hCNm1_pos).mp hrat_m1
    linarith
  let Y_N := blockWeightPMF F hF B hN1 (blockSatQ F β D N)
  have hY_eq : Y_N = separatedBlockPMF F hF B hN1 (blockSatQ_mem_Ioo F β D N).1.le
      (blockSatQ_mem_Ioo F β D N).2.le :=
    blockWeightPMF_eq_of_mem_Icc F hF B hN1 _ _
  have hwd : RenyiDeficitWellDefined α h Y_N :=
    hY_eq ▸ renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN1 _ _ hα0
  have hdef_le : listSidonDeficit g α h Y_N ≤ C := by
    have hceq : listSidonDeficit g α h Y_N = C_fn N := by
      dsimp only [C_fn, Y_N]; simp only [hN1, ↓reduceDIte]
    exact hceq ▸ hCN_le
  have hstab : sidonDeletionCost g h Y_N ≤ extremalListStabilityZ g α β D h C := by
    rw [extremalListStabilityZ_def]
    exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      ⟨Y_N, hwd, hdef_le, hbud hN1, rfl⟩
  have hcost : sidonDeletionCost g h Y_N = γ * blockSatQ F β D N := by
    rw [hY_eq, sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac hh hg hF hFM hFh1 hB
      hN1 _ _]
    dsimp only [γ]; ring
  have hrpow_half : (1 / 2 : ℝ) ^ θ * C ^ θ ≤ (C_fn N) ^ θ := by
    rw [← Real.mul_rpow (by norm_num) hC0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hθ_pos.le
  calc c₁ * C ^ θ
      = (κ / 2) * ((1 / 2 : ℝ) ^ θ * C ^ θ) := by dsimp only [c₁]; ring
    _ ≤ (κ / 2) * (C_fn N) ^ θ := mul_le_mul_of_nonneg_left hrpow_half (by positivity)
    _ ≤ γ * blockSatQ F β D N :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hCN_pos _)).mp hrat
    _ = sidonDeletionCost g h Y_N := hcost.symm
    _ ≤ extremalListStabilityZ g α β D h C := hstab

/-- Subcritical lower bound over all abelian groups in the balance regime $h\alpha > 1$,
$0 < \beta < 1$, $\beta \le \alpha$:
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \ge c_1 C^{(1-\beta)/(h\alpha-\beta)}$ for all small $C > 0$. -/
theorem exists_pos_le_extremalListStability_of_mul_gt_one_lt_one {h g : ℕ} (hh : 2 ≤ h)
    (hg : 1 ≤ g) {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hhα : 1 < (h : ℝ) * α) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ ((1 - β) / ((h : ℝ) * α - β)) ≤ extremalListStability g α β D h C := by
  obtain ⟨c₁, hc₁, C₀, hC₀, hZ⟩ :=
    exists_pos_le_extremalListStabilityZ_of_mul_gt_one_lt_one hh hg hβ0 hβ1 hβα hhα hD
  exact ⟨c₁, hc₁, C₀, hC₀, fun C hC ↦ (hZ C hC).trans
    (extremalListStabilityZ_le_extremalListStability g α β D h C)⟩

/-- Unified subcritical lower bound over `ℤ` with exponent `phaseExponent h α β` across both
$h\alpha \le 1$ and $h\alpha > 1$ when $h \ge 2$, $g \ge 1$, $0 < \beta < 1$, $\beta \le \alpha$,
and $D > 0$. -/
theorem exists_pos_le_extremalListStabilityZ_rpow_phaseExponent {h g : ℕ} (hh : 2 ≤ h)
    (hg : 1 ≤ g) {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ phaseExponent h α β ≤ extremalListStabilityZ g α β D h C := by
  rw [phaseExponent_eq_ite hh hβ0 hβ1 hβα]
  split_ifs with hhα
  · exact exists_pos_le_extremalListStabilityZ_of_mul_le_one hh hg (hβ0.trans_le hβα) hhα hβ0 hD
  · exact exists_pos_le_extremalListStabilityZ_of_mul_gt_one_lt_one hh hg hβ0 hβ1 hβα
      (not_le.mp hhα) hD

/-- Unified subcritical lower bound over all abelian groups with exponent `phaseExponent h α β`
across both $h\alpha \le 1$ and $h\alpha > 1$ when $h \ge 2$, $g \ge 1$, $0 < \beta < 1$,
$\beta \le \alpha$, and $D > 0$. -/
theorem exists_pos_le_extremalListStability_rpow_phaseExponent {h g : ℕ} (hh : 2 ≤ h)
    (hg : 1 ≤ g) {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ phaseExponent h α β ≤ extremalListStability g α β D h C := by
  obtain ⟨c₁, hc₁, C₀, hC₀, hZ⟩ :=
    exists_pos_le_extremalListStabilityZ_rpow_phaseExponent hh hg hβ0 hβ1 hβα hD
  exact ⟨c₁, hc₁, C₀, hC₀, fun C hC ↦ (hZ C hC).trans
    (extremalListStabilityZ_le_extremalListStability g α β D h C)⟩

end SubcriticalLowerBounds

end Papers.arxiv_2609_23922
end
