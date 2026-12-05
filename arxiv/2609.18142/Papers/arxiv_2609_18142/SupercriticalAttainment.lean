/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Continuity
public import PaperLib.Analysis.Sobolev.SharpEuclidean.DimensionLowerBound
public import Papers.arxiv_2609_18142.ConstrainedMinimization
public import Papers.arxiv_2609_18142.NearCriticalUpperBound
public import Papers.arxiv_2609_18142.Q1SobolevBridge

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Attainment for the Lattice Born--Infeld Sobolev Inequality

This module completes the proof of near-critical supercritical attainment of the optimal
Born--Infeld Sobolev constant $C_{N,\alpha}$ on the integer lattice graph $\mathbb{Z}^N$
($N \ge 3$):

1. **Large-constraint lower bound (`lem:lower-bound-at-infinity`)**: combining the pointwise
   Born--Infeld lower bound $\kappa_{p_\alpha}$, the $Q_1$-interpolation Sobolev comparison
   (`Papers.arxiv_2609_18142.sharp_sobolev_q1Interpolant_le_latticeD1p`), and the asymptotic
   $L^\alpha$ norm equivalence
   (`Papers.arxiv_2609_18142.lem_interpolant_norm_asymptotics_integral`) yields
   $\liminf_{t \to \infty} m(t) / t^{p_\alpha} \ge
     (\kappa_{p_\alpha} / N^{p_\alpha/2 - 1}) S_{p_\alpha}^{\mathbb{R}^N}$,
   and passing to the limit $\alpha \to (2^*)^+$ gives
   $\liminf_{t \to \infty} m(t) / t^{p_\alpha} \ge \frac{1}{2} S_2^{\mathbb{R}^N} - \eta$
   for $\alpha$ sufficiently close to $2^*$.
2. **Dimension lower bound (`lem:S2-lower-bound`)**:
   $S_2^{\mathbb{R}^N} > 2N - 1$ for every $N \ge 3$ (from
   `Sobolev.two_mul_sub_one_lt_sharpSobolevConst_two_rpow_neg_two`).
3. **Small-constraint blowup (`eq:mt-small-t`)**: via the critical discrete Sobolev inequality and
   the monotonicity of discrete $\ell^q$ norms, $m(t) \ge \frac{1}{2} \mathcal{S}_2 t^2$ for all
   $t > 0$, hence $m(t) / t^{p_\alpha} \to +\infty$ as $t \to 0^+$.
4. **Near-critical supercritical attainment (`thm:achieved`)**: strict variational separation
   $C_{N,\alpha} < \frac{2N-1}{2} < \frac{1}{2} S_2^{\mathbb{R}^N} - \eta \le
     \liminf_{t\to\infty} m(t)/t^{p_\alpha}$
   confines minimizing sequences for $m(t)/t^{p_\alpha}$ to a compact subinterval
   $[c, C] \subset (0, \infty)$; lower semicontinuity and constrained attainment then yield a
   nonnegative Schwarz-symmetric extremal function $u_0 \in X \cap \Sigma \setminus \{0\}$.

## Main declarations

- `Papers.arxiv_2609_18142.lower_bound_liminf_constrainedMin_div`
- `Papers.arxiv_2609_18142.lem_lower_bound_at_infinity`
- `Papers.arxiv_2609_18142.lem_S2_lower_bound`
- `Papers.arxiv_2609_18142.constrainedMin_ge_half_sobolev_mul_sq`
- `Papers.arxiv_2609_18142.tendsto_constrainedMin_div_nhdsGT_zero`
- `Papers.arxiv_2609_18142.exists_near_critical_strict_gap`
- `Papers.arxiv_2609_18142.thm_achieved`

## Source correspondence

Formalizes Section 4.3 (`\label{lem:lower-bound-at-infinity}`, and the proof of
`\label{achieved}`) of
`Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

public section

open Filter Topology MeasureTheory DiscreteSobolev
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_18142

/-! ### 1. Large-constraint lower bound (`lem:lower-bound-at-infinity`) -/

section LowerBoundAtInfinity

private lemma kappa_mul_norm_pAlpha_le_bornInfeldEnergy {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N ≤ α) {u : LatticeD1p N 2 one_le_two}
    (hu : u ∈ admissibleSet N)
    {hp1 : 1 ≤ pAlpha N α} {w : LatticeD1p N (pAlpha N α) hp1}
    (hw_norm : ‖w‖ ^ pAlpha N α =
      latticeEdgeEnergySum N (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ pAlpha N α)) :
    kappaConst (pAlpha N α) * ‖w‖ ^ pAlpha N α ≤ bornInfeldEnergy u := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans_le hα
  have hp2 : 2 ≤ pAlpha N α := (two_le_pAlpha_iff hN hα0).mpr hα
  rw [hw_norm, ← latticeEdgeEnergySum_mul_left, bornInfeldEnergy_def]
  refine latticeEdgeEnergySum_mono_of_nonneg
    (fun x y ↦ mul_nonneg (kappaConst_pos hp2).le (Real.rpow_nonneg (abs_nonneg _) _))
    (fun x y hxy ↦ ?_) (summable_bornInfeldDensity hu)
  have hadm := hu x y hxy
  have hs : |LatticeD1p.edgeDiff u x y| ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [abs_nonneg (LatticeD1p.edgeDiff u x y)]⟩
  have hexp : (|LatticeD1p.edgeDiff u x y| ^ 2) ^ (pAlpha N α / 2) =
      |LatticeD1p.edgeDiff u x y| ^ pAlpha N α := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  simpa only [hexp] using kappaConst_mul_rpow_le_one_sub_sqrt hp2 hs

private lemma exists_seq_realizing_liminf_atTop {f : ℝ → ℝ} {r : ℝ}
    (hlim : Filter.liminf (fun t : ℝ ↦ (f t : EReal)) atTop = (r : EReal)) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n ↦ f (t n)) atTop (𝓝 r) := by
  have hex : ∀ n : ℕ, ∃ s : ℝ, ((n : ℝ) + 1) ≤ s ∧ f s < r + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : Filter.liminf (fun t : ℝ ↦ (f t : EReal)) atTop <
        ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hlim, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ s : ℝ in atTop, ((n : ℝ) + 1) ≤ s := eventually_ge_atTop _
    obtain ⟨s, hfs, hs⟩ := (hfreq.and_eventually hev).exists
    exact ⟨s, hs, EReal.coe_lt_coe_iff.mp hfs⟩
  choose t ht_ge ht_lt using hex
  have ht_pos : ∀ n, 0 < t n := fun n ↦ lt_of_lt_of_le (by positivity) (ht_ge n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_tend : Tendsto (fun n ↦ f (t n)) atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgt : ((r - ε : ℝ) : EReal) < Filter.liminf (fun s : ℝ ↦ (f s : EReal)) atTop := by
      rw [hlim, EReal.coe_lt_coe_iff]
      linarith
    have hev_lo : ∀ᶠ s : ℝ in atTop, r - ε < f s := by
      have h := Filter.eventually_lt_of_lt_liminf hgt (by isBoundedDefault)
      exact h.mono fun s hs ↦ EReal.coe_lt_coe_iff.mp hs
    have hev_lo_n : ∀ᶠ n : ℕ in atTop, r - ε < f (t n) := ht_top.eventually hev_lo
    have hev_hi_n : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_lo_n.and hev_hi_n)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN₀ n hn
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [ht_lt n]⟩
  exact ⟨t, ht_pos, ht_top, hf_tend⟩

/-- Fixed-exponent large-constraint lower bound (`3 ≤ N`, `criticalExp N < α`):
`κ_{p_α} N^{1 - p_α/2} S_{p_α}^{ℝ^N} ≤ liminf_{t → ∞} m(t) / t^{p_α}`. -/
theorem lower_bound_liminf_constrainedMin_div {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α) :
    ((kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
        TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α) : ℝ) : EReal) ≤
      Filter.liminf (fun t : ℝ ↦
        ((constrainedMin hN α t / t ^ (pAlpha N α) : ℝ) : EReal)) atTop := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp2 : 2 ≤ pAlpha N α := ((two_lt_pAlpha_iff hN hα0).mpr hα).le
  have hp1 : 1 ≤ pAlpha N α := one_le_two.trans hp2
  have hpN : pAlpha N α < (N : ℝ) := pAlpha_lt_N (by omega) hα0
  have hp_pos : 0 < pAlpha N α := by linarith
  let q : ℝ → ℝ := fun t ↦ constrainedMin hN α t / t ^ (pAlpha N α)
  set L : EReal := Filter.liminf (fun t : ℝ ↦ (q t : EReal)) atTop with hL_def
  change _ ≤ L
  have hL_nn : (0 : EReal) ≤ L := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact EReal.coe_nonneg.mpr
      (div_nonneg (constrainedMin_nonneg hN α t) (Real.rpow_nonneg ht.le _))
  cases hL : L using EReal.rec with
  | bot =>
    rw [hL] at hL_nn
    exact absurd hL_nn (not_le_of_gt EReal.bot_lt_zero)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    have hL' : Filter.liminf (fun t : ℝ ↦ (q t : EReal)) atTop = (r : EReal) := by
      rw [← hL_def, hL]
    have hfin : Filter.liminf (fun t : ℝ ↦ (q t : EReal)) atTop < ⊤ := by
      rw [hL']; exact EReal.coe_lt_top r
    obtain ⟨t, ht_pos, ht_top, hq_tend⟩ := exists_seq_realizing_liminf_atTop hL'
    have ht_lim : Tendsto (fun n ↦ (q (t n) : EReal)) atTop
        (𝓝 (Filter.liminf (fun s : ℝ ↦ (q s : EReal)) atTop)) := by
      rw [hL']
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hq_tend
    choose u hu_mem hu_tsum hu_min using
      fun n ↦ exists_minimizer_constrainedMin hN hα (ht_pos n)
    let Cα : ℝ := kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
      TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α)
    have hbound : ∀ n : ℕ,
        Cα * ((∫ ξ : EuclideanSpace ℝ (Fin N),
          |q1Interpolant (LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^ (1 / α) / t n) ^
          (pAlpha N α) ≤ q (t n) := by
      intro n
      obtain ⟨w, hw_fun, hw_norm⟩ :=
        exists_latticeD1p_pAlpha_of_mem_admissibleSet hN hα.le (hu_mem n).1
      have hbi : kappaConst (pAlpha N α) * ‖w‖ ^ pAlpha N α ≤ constrainedMin hN α (t n) := by
        rw [← hu_min n]
        exact kappa_mul_norm_pAlpha_le_bornInfeldEnergy hN hα.le (hu_mem n).1 hw_norm
      have hsob := sharp_sobolev_q1Interpolant_le_latticeD1p hp2 hpN w
      rw [hw_fun, sobolevConjugate_pAlpha (by omega) hα0] at hsob
      have hNpow_pos : 0 < (N : ℝ) ^ (pAlpha N α / 2 - 1) := Real.rpow_pos_of_pos hN0 _
      have htp_pos : 0 < (t n) ^ (pAlpha N α) := Real.rpow_pos_of_pos (ht_pos n) _
      have hint_nn : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin N),
          |q1Interpolant (LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hexp_eq : ((N : ℝ) - pAlpha N α) / (N : ℝ) = (1 / α) * pAlpha N α := by
        have hden : (N : ℝ) + α ≠ 0 := by linarith
        rw [pAlpha_def]
        field_simp [hN0.ne', hα0.ne', hden]
        ring
      have hnorm_pow :
          ((∫ ξ : EuclideanSpace ℝ (Fin N),
            |q1Interpolant (LatticeD1p.toFun (by norm_num)
              (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^ (1 / α) / t n) ^
            (pAlpha N α) =
          (∫ ξ : EuclideanSpace ℝ (Fin N),
            |q1Interpolant (LatticeD1p.toFun (by norm_num)
              (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^
            (((N : ℝ) - pAlpha N α) / (N : ℝ)) / (t n) ^ (pAlpha N α) := by
        rw [Real.div_rpow (Real.rpow_nonneg hint_nn _) (ht_pos n).le,
          ← Real.rpow_mul hint_nn, hexp_eq]
      rw [hnorm_pow]
      have h1 : kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
          (TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α) *
            (∫ ξ : EuclideanSpace ℝ (Fin N),
              |q1Interpolant (LatticeD1p.toFun (by norm_num)
                (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^
              (((N : ℝ) - pAlpha N α) / (N : ℝ))) ≤
          constrainedMin hN α (t n) := by
        calc kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
              (TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α) *
                (∫ ξ : EuclideanSpace ℝ (Fin N),
                  |q1Interpolant (LatticeD1p.toFun (by norm_num)
                    (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^
                  (((N : ℝ) - pAlpha N α) / (N : ℝ)))
            ≤ kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
                ((N : ℝ) ^ (pAlpha N α / 2 - 1) * ‖w‖ ^ pAlpha N α) :=
              mul_le_mul_of_nonneg_left hsob (div_nonneg (kappaConst_pos hp2).le hNpow_pos.le)
          _ = kappaConst (pAlpha N α) * ‖w‖ ^ pAlpha N α := by
              field_simp [hNpow_pos.ne']
          _ ≤ constrainedMin hN α (t n) := hbi
      have h2 := div_le_div_of_nonneg_right h1 htp_pos.le
      refine le_trans ?_ h2
      dsimp [Cα]
      ring_nf; exact le_rfl
    have hasym := lem_interpolant_norm_asymptotics_integral hN hα hfin ht_pos ht_top ht_lim
      (fun n ↦ (hu_mem n).1) hu_tsum hu_min
    have hlhs_tend : Tendsto (fun n ↦
        Cα * ((∫ ξ : EuclideanSpace ℝ (Fin N),
          |q1Interpolant (LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) (u n)) ξ| ^ α) ^ (1 / α) / t n) ^
          (pAlpha N α)) atTop (𝓝 Cα) := by
      have hrpow := (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp hasym
      simpa only [Function.comp_def, Real.one_rpow, mul_one] using hrpow.const_mul Cα
    exact le_of_tendsto_of_tendsto hlhs_tend hq_tend (Eventually.of_forall hbound)

/-- Asymptotic lower bound at infinity near the critical exponent (`3 ≤ N`, `0 < η`): there exists
`ε > 0` such that for all `α ∈ (2^*, 2^* + ε)`,
`(1 / 2) S_2^{ℝ^N} - η ≤ liminf_{t → ∞} m(t) / t^{p_α}`. -/
theorem lem_lower_bound_at_infinity {N : ℕ} (hN : 3 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ α : ℝ, criticalExp N < α → α < criticalExp N + ε →
        (((1 / 2 : ℝ) * TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) - η : ℝ) : EReal) ≤
          Filter.liminf (fun t : ℝ ↦
            ((constrainedMin hN α t / t ^ (pAlpha N α) : ℝ) : EReal)) atTop := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_tend : Tendsto (pAlpha N) (𝓝[>] (criticalExp N)) (𝓝[>] 2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pAlpha_nhdsGT_criticalExp hN) ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : criticalExp N < α)
    exact (two_lt_pAlpha_iff hN ((criticalExp_pos hN).trans hα)).mpr hα
  have hκ_tend : Tendsto (fun α ↦ kappaConst (pAlpha N α))
      (𝓝[>] (criticalExp N)) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_kappaConst_nhdsGT_two.comp hp_tend
  have hNpow_tend : Tendsto (fun α ↦ (N : ℝ) ^ (pAlpha N α / 2 - 1))
      (𝓝[>] (criticalExp N)) (𝓝 1) := by
    have hexp : Tendsto (fun α ↦ pAlpha N α / 2 - 1) (𝓝[>] (criticalExp N)) (𝓝 0) := by
      have h := ((tendsto_pAlpha_nhdsGT_criticalExp hN).div_const 2).sub_const 1
      norm_num at h
      exact h
    have hcont : ContinuousAt (fun s : ℝ ↦ (N : ℝ) ^ s) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl hN0.ne')
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hexp
  have hS_tend : Tendsto (fun α ↦ TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α))
      (𝓝[>] (criticalExp N)) (𝓝 (TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ))) :=
    (Sobolev.tendsto_sharpSobolevConst_rpow_neg_nhdsGT_two hN).comp hp_tend
  have hprod_tend : Tendsto (fun α ↦
      kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
        TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α))
      (𝓝[>] (criticalExp N))
      (𝓝 ((1 / 2 : ℝ) * TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ))) := by
    have hdiv := hκ_tend.div hNpow_tend one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.mul hS_tend
  have hev : ∀ᶠ α in 𝓝[>] (criticalExp N),
      (1 / 2 : ℝ) * TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) - η <
        kappaConst (pAlpha N α) / (N : ℝ) ^ (pAlpha N α / 2 - 1) *
          TauCeti.sharpSobolevConst N (pAlpha N α) ^ (-pAlpha N α) :=
    hprod_tend.eventually (lt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  refine ⟨ε, hε_pos, fun α hα_gt hα_lt ↦ ?_⟩
  have hdist : dist α (criticalExp N) < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα_gt)]
    linarith
  have hlt := hε hdist hα_gt
  exact (EReal.coe_le_coe_iff.mpr hlt.le).trans (lower_bound_liminf_constrainedMin_div hN hα_gt)

end LowerBoundAtInfinity

/-! ### 2. Strict dimensional bound for `S_2^{ℝ^N}` (`lem:S2-lower-bound`) -/

section DimensionLowerBound

/-- For every `3 ≤ N`, the sharp Euclidean `W^{1,2}` Sobolev constant satisfies
`2 * N - 1 < S_2^{ℝ^N}` (in convention `S_2^{ℝ^N} = sharpSobolevConst N 2 ^ (-2)`). -/
theorem lem_S2_lower_bound {N : ℕ} (hN : 3 ≤ N) :
    2 * (N : ℝ) - 1 < TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) :=
  Sobolev.two_mul_sub_one_lt_sharpSobolevConst_two_rpow_neg_two hN

end DimensionLowerBound

/-! ### 3. Small-constraint lower bound and blowup as `t → 0⁺` (`eq:mt-small-t`) -/

section SmallConstraintBlowup

private lemma rpow_le_norm_toLpStar_of_criticalExp_le {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N ≤ α) (u : LatticeD1p N 2 (by norm_num)) :
    (∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ≤
    ‖LatticeD1p.toLpStar (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u‖ ^ α := by
  have hc_pos : 0 < criticalExp N := criticalExp_pos hN
  have hα_pos : 0 < α := hc_pos.trans_le hα
  let f : (Fin N → ℤ) → ℝ :=
    LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u
  let M : ℝ := ‖LatticeD1p.toLpStar (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u‖
  have hM_nn : 0 ≤ M := lp.norm_nonneg' _
  have hsumm_c : Summable (fun x : Fin N → ℤ ↦ |f x| ^ criticalExp N) := by
    rw [criticalExp_eq_sobolevConjugate]
    exact (memℓp_iff_summable_rpow (criticalExp_eq_sobolevConjugate N ▸ hc_pos) f).mp
      (LatticeD1p.memℓp_toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
  have htsum_c : ∑' x : Fin N → ℤ, |f x| ^ criticalExp N = M ^ criticalExp N := by
    simpa only [← criticalExp_eq_sobolevConjugate, M] using
      (LatticeD1p.norm_toLpStar_rpow_eq_tsum (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u).symm
  have hsumm_α : Summable (fun x : Fin N → ℤ ↦ |f x| ^ α) :=
    (memℓp_iff_summable_rpow hα_pos f).mp (memℓp_toFun_of_criticalExp_le hN hα u)
  have hpt_le_M : ∀ x : Fin N → ℤ, |f x| ≤ M := by
    intro x
    have hpow : |f x| ^ criticalExp N ≤ M ^ criticalExp N := by
      rw [← htsum_c]
      exact hsumm_c.le_tsum x fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM_nn hc_pos).mp hpow
  have hpt : ∀ x : Fin N → ℤ, |f x| ^ α ≤ M ^ (α - criticalExp N) * |f x| ^ criticalExp N := by
    intro x
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hα_pos.ne', Real.zero_rpow hc_pos.ne', mul_zero]
    · have hsplit : |f x| ^ α = |f x| ^ (α - criticalExp N) * |f x| ^ criticalExp N := by
        rw [← Real.rpow_add hpos, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hpt_le_M x) (sub_nonneg.mpr hα))
        (Real.rpow_nonneg (abs_nonneg _) _)
  calc ∑' x : Fin N → ℤ, |f x| ^ α
      ≤ ∑' x : Fin N → ℤ, M ^ (α - criticalExp N) * |f x| ^ criticalExp N :=
        hsumm_α.tsum_le_tsum hpt (hsumm_c.mul_left _)
    _ = M ^ (α - criticalExp N) * ∑' x : Fin N → ℤ, |f x| ^ criticalExp N := tsum_mul_left
    _ = M ^ (α - criticalExp N) * M ^ criticalExp N := by rw [htsum_c]
    _ = M ^ α := by
        rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
        · rw [← hM0, Real.zero_rpow hc_pos.ne', Real.zero_rpow hα_pos.ne', mul_zero]
        · rw [← Real.rpow_add hMpos, sub_add_cancel]

/-- Quadratic lower bound on the constrained minimum (`3 ≤ N`, `criticalExp N < α`, `0 < t`):
`(1 / 2) * S_2 * t ^ 2 ≤ constrainedMin hN α t`. -/
theorem constrainedMin_ge_half_sobolev_mul_sq {N : ℕ} (hN : 3 ≤ N) {α t : ℝ}
    (hα : criticalExp N < α) (ht : 0 < t) :
    (1 / 2 : ℝ) * latticeSobolevConst N 2 (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) * t ^ 2 ≤
      constrainedMin hN α t := by
  have hα2 : 2 < α := (two_lt_criticalExp hN).trans hα
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  rw [constrainedMin_def]
  refine le_csInf (constrainedMin_set_nonempty hN hα2 ht) ?_
  rintro _ ⟨u, hu_adm, _, hu_tsum, rfl⟩
  have ht_le_M : t ≤ ‖LatticeD1p.toLpStar (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u‖ := by
    have hpow : t ^ α ≤ ‖LatticeD1p.toLpStar (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u‖ ^ α := by
      rw [← hu_tsum]
      exact rpow_le_norm_toLpStar_of_criticalExp_le hN hα.le u
    exact (Real.rpow_le_rpow_iff ht.le (lp.norm_nonneg' _) hα0).mp hpow
  have hS_nn : 0 ≤ latticeSobolevConst N 2 (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) :=
    (latticeSobolevConst_pos (by norm_num) (by exact_mod_cast (by omega : 2 < N))).le
  have hsob : latticeSobolevConst N 2 (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) *
      ‖LatticeD1p.toLpStar (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa only [Real.rpow_two] using
      latticeSobolevConst_mul_norm_toLpStar_rpow_le
        (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u
  have hsq : t ^ 2 ≤ ‖LatticeD1p.toLpStar (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 := by
    nlinarith [ht, ht_le_M, lp.norm_nonneg' (LatticeD1p.toLpStar (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u)]
  calc (1 / 2 : ℝ) * latticeSobolevConst N 2 (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) * t ^ 2
      ≤ (1 / 2 : ℝ) * (latticeSobolevConst N 2 (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) *
        ‖LatticeD1p.toLpStar (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hS_nn) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hsob (by norm_num)
    _ ≤ bornInfeldEnergy u := half_norm_sq_le_bornInfeldEnergy hu_adm

/-- Small-constraint blowup (`3 ≤ N`, `criticalExp N < α`):
`constrainedMin hN α t / t ^ (pAlpha N α) → +∞` as `t → 0⁺`. -/
theorem tendsto_constrainedMin_div_nhdsGT_zero {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α) :
    Tendsto (fun t : ℝ ↦ constrainedMin hN α t / t ^ (pAlpha N α)) (𝓝[>] 0) atTop := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hp2 : 2 < pAlpha N α := (two_lt_pAlpha_iff hN hα0).mpr hα
  let c : ℝ := (1 / 2 : ℝ) * latticeSobolevConst N 2 (by norm_num)
    (by exact_mod_cast (by omega : 2 < N))
  have hc_pos : 0 < c := mul_pos (by norm_num)
    (latticeSobolevConst_pos (by norm_num) (by exact_mod_cast (by omega : 2 < N)))
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0,
      c * t ^ (2 - pAlpha N α) ≤ constrainedMin hN α t / t ^ (pAlpha N α) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htp_pos : 0 < t ^ (pAlpha N α) := Real.rpow_pos_of_pos ht _
    have hge := constrainedMin_ge_half_sobolev_mul_sq hN hα ht
    have hdiv := div_le_div_of_nonneg_right hge htp_pos.le
    refine le_trans ?_ hdiv
    rw [mul_div_assoc, Real.rpow_sub ht, Real.rpow_two]
  have hrpow_top : Tendsto (fun t : ℝ ↦ t ^ (2 - pAlpha N α)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := (tendsto_rpow_atTop (sub_pos.mpr hp2)).comp hinv
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_def, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
  exact tendsto_atTop_mono' _ hlow (hrpow_top.const_mul_atTop hc_pos)

end SmallConstraintBlowup

/-! ### 4. Strict variational separation and proof of `thm:achieved` -/

section Attainment

/-- Strict variational gap near the critical exponent (`3 ≤ N`): there exists `ε₀ > 0` such that
for every `criticalExp N < α < criticalExp N + ε₀`,
`C_{N,α} < liminf_{t → ∞} m(t) / t^{p_α}`. -/
theorem exists_near_critical_strict_gap {N : ℕ} (hN : 3 ≤ N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ α : ℝ, criticalExp N < α → α < criticalExp N + ε₀ →
        ((optimalConst hN α : ℝ) : EReal) <
          Filter.liminf (fun t : ℝ ↦
            ((constrainedMin hN α t / t ^ (pAlpha N α) : ℝ) : EReal)) atTop := by
  have hS2 : 2 * (N : ℝ) - 1 < TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) :=
    lem_S2_lower_bound hN
  let η : ℝ := ((1 / 2 : ℝ) * TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) -
      (2 * (N : ℝ) - 1) / 2) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_near_critical_optimalConst_lt hN
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := lem_lower_bound_at_infinity hN hη_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun α hα_gt hα_lt ↦ ?_⟩
  have hup : optimalConst hN α < (2 * (N : ℝ) - 1) / 2 :=
    hε₁ α hα_gt (lt_of_lt_of_le hα_lt (by linarith [min_le_left ε₁ ε₂]))
  have hmid : (2 * (N : ℝ) - 1) / 2 <
      (1 / 2 : ℝ) * TauCeti.sharpSobolevConst N 2 ^ (-2 : ℝ) - η := by
    dsimp [η]; linarith
  have hlow := hε₂ α hα_gt (lt_of_lt_of_le hα_lt (by linarith [min_le_right ε₁ ε₂]))
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (hup.trans hmid)) hlow

/-- Main supercritical attainment theorem (`thm:achieved`, `3 ≤ N`): there exists `ε₀ > 0` such
that for every `α` with `criticalExp N < α < criticalExp N + ε₀`, the optimal Born--Infeld
Sobolev constant `optimalConst hN α` is attained by a nonzero nonnegative Schwarz-symmetric
admissible function `u₀ ∈ admissibleSet N ∩ symmetricCone hN`. -/
theorem thm_achieved {N : ℕ} (hN : 3 ≤ N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ α : ℝ, criticalExp N < α → α < criticalExp N + ε₀ →
        ∃ u₀ ∈ admissibleSet N ∩ symmetricCone hN,
          u₀ ≠ 0 ∧
          bornInfeldEnergy u₀ /
            (∑' x : Fin N → ℤ,
              |LatticeD1p.toFun (by norm_num)
                (by exact_mod_cast (by omega : 2 < N)) u₀ x| ^ α) ^
              ((N : ℝ) / ((N : ℝ) + α)) =
            optimalConst hN α := by
  obtain ⟨ε₀, hε₀_pos, hgap⟩ := exists_near_critical_strict_gap hN
  refine ⟨ε₀, hε₀_pos, fun α hα_gt hα_lt ↦ ?_⟩
  have hα2 : 2 < α := (two_lt_criticalExp hN).trans hα_gt
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα_gt
  let q : ℝ → ℝ := fun t ↦ constrainedMin hN α t / t ^ (pAlpha N α)
  have hC_eq : optimalConst hN α = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = q t} :=
    optimalConst_eq_sInf_constrainedMin_div hN hα_gt
  have hQ_ne : {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = q t}.Nonempty := ⟨q 1, 1, zero_lt_one, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ tn : ℝ, 0 < tn ∧ q tn < optimalConst hN α + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = q t} <
        optimalConst hN α + 1 / ((n : ℝ) + 1) := by
      rw [← hC_eq]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨tn, htn_pos, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt hQ_ne hlt
    exact ⟨tn, htn_pos, hq_lt⟩
  choose t ht_pos ht_q_lt using hex_seq
  have ht_q_ge : ∀ n : ℕ, optimalConst hN α ≤ q (t n) := fun n ↦
    optimalConst_le_constrainedMin_div hN hα2 (ht_pos n)
  have hq_tend : Tendsto (fun n ↦ q (t n)) atTop (𝓝 (optimalConst hN α)) := by
    have hup : Tendsto (fun n : ℕ ↦ optimalConst hN α + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (optimalConst hN α)) := by
      simpa using (tendsto_const_nhds (x := optimalConst hN α)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ht_q_ge
      (fun n ↦ (ht_q_lt n).le)
  have hstrict : ((optimalConst hN α : ℝ) : EReal) <
      Filter.liminf (fun s : ℝ ↦ (q s : EReal)) atTop := hgap α hα_gt hα_lt
  obtain ⟨μ, hC_lt_μ, hμ_lt_L⟩ :
      ∃ μ : ℝ, optimalConst hN α < μ ∧
        (μ : EReal) < Filter.liminf (fun s : ℝ ↦ (q s : EReal)) atTop := by
    cases hL : Filter.liminf (fun s : ℝ ↦ (q s : EReal)) atTop using EReal.rec with
    | bot =>
      rw [hL] at hstrict
      exact absurd hstrict (not_lt_of_ge bot_le)
    | top =>
      exact ⟨optimalConst hN α + 1, by linarith, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hL, EReal.coe_lt_coe_iff] at hstrict
      exact ⟨(optimalConst hN α + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hev_hi : ∀ᶠ s : ℝ in atTop, μ < q s := by
    have h := Filter.eventually_lt_of_lt_liminf hμ_lt_L (by isBoundedDefault)
    exact h.mono fun s hs ↦ EReal.coe_lt_coe_iff.mp hs
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hev_hi
  have hev_lo : ∀ᶠ s : ℝ in 𝓝[>] 0, μ < q s :=
    (tendsto_constrainedMin_div_nhdsGT_zero hN hα_gt).eventually (eventually_gt_atTop μ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lo
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hev_lo
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  let C : ℝ := max B₀ c
  have hc_le_C : c ≤ C := le_max_right B₀ c
  have hev_n : ∀ᶠ n : ℕ in atTop, q (t n) < μ :=
    hq_tend.eventually (gt_mem_nhds hC_lt_μ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_n
  have ht_mem : ∀ k : ℕ, t (k + N₀) ∈ Set.Icc c C := by
    intro k
    have hq_lt : q (t (k + N₀)) < μ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hlo : c ≤ t (k + N₀) := by
      by_contra hlt
      push Not at hlt
      have hdist : dist (t (k + N₀)) 0 < c₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos _)]
        dsimp [c] at hlt
        linarith
      have := hc₀ hdist (ht_pos _)
      linarith
    have hhi : t (k + N₀) ≤ C := by
      by_contra hgt
      push Not at hgt
      have hgeB : B₀ ≤ t (k + N₀) := le_trans (le_max_left B₀ c) hgt.le
      have := hB₀ (t (k + N₀)) hgeB
      linarith
    exact ⟨hlo, hhi⟩
  obtain ⟨t₀, ht₀_mem, φ, hφ_mono, ht_sub⟩ := isCompact_Icc.tendsto_subseq ht_mem
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hc_pos ht₀_mem.1
  have hsub_q_tend : Tendsto (fun k ↦ q (t (φ k + N₀))) atTop (𝓝 (optimalConst hN α)) :=
    (hq_tend.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
  have hlsc := constrainedMin_div_le_liminf hN hα_gt ht₀_pos
    (fun k ↦ ht_pos (φ k + N₀)) ht_sub
  have hliminf_eq :
      Filter.liminf (fun k ↦ (q (t (φ k + N₀)) : EReal)) atTop =
        ((optimalConst hN α : ℝ) : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hsub_q_tend).liminf_eq
  rw [hliminf_eq, EReal.coe_le_coe_iff] at hlsc
  have hq_t0_eq : q t₀ = optimalConst hN α :=
    le_antisymm hlsc (optimalConst_le_constrainedMin_div hN hα2 ht₀_pos)
  obtain ⟨u₀, hu₀_mem, hu₀_tsum, hu₀_J⟩ := exists_minimizer_constrainedMin hN hα_gt ht₀_pos
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    subst h0
    have hzero : (0 : ℝ) = t₀ ^ α := by
      simpa only [LatticeD1p.toFun_zero, Pi.zero_apply, abs_zero, Real.zero_rpow hα0.ne',
        tsum_zero] using hu₀_tsum
    exact (Real.rpow_pos_of_pos ht₀_pos α).ne hzero
  refine ⟨u₀, hu₀_mem, hu₀_ne, ?_⟩
  rw [hu₀_J, hu₀_tsum, ← Real.rpow_mul ht₀_pos.le,
    show α * ((N : ℝ) / ((N : ℝ) + α)) = pAlpha N α by rw [pAlpha_def]; ring]
  exact hq_t0_eq

end Attainment

end Papers.arxiv_2609_18142
