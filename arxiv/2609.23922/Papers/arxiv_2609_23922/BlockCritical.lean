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

public import Papers.arxiv_2609_23922.RemovalPrinciple
public import Papers.arxiv_2609_23922.BlockDeficits

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical Shannon Regime: Sharp Logarithmic Rate

This module formalizes the matching lower bound and sharp logarithmic asymptotic
$\Phi^{[g]}_{\alpha,1,D,h}(C) \log(1/C) \to (h\alpha - 1)D$ as $C \to 0^+$ for $h \ge 2$,
$g \ge 1$, $\alpha \ge 1$, and $D > 0$ of Jae Oh Woo's paper *"Rényi stability
of $B_h$ sets: a two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.critSatQ`,
  `Papers.arxiv_2609_23922.critSatQ_mem_Ioo`,
  `Papers.arxiv_2609_23922.eventually_critSatQ_eq`:
  critical Shannon budget-saturating weight sequence $q_N \in (0, 1/2)$ solving
  $\eta(q_N) + q_N \log(|F| N) = D$.
* `Papers.arxiv_2609_23922.tendsto_extremalListStabilityZ_mul_log_one`,
  `Papers.arxiv_2609_23922.tendsto_extremalListStability_mul_log_one`:
  sharp critical logarithmic limits over $\mathbb{Z}$ and over all abelian groups $G$.

## Source correspondence

* `\label{sec:crit}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section CriticalShannonRegime

private lemma tendsto_log_one_add_div' :
    Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  simpa [Real.log_one, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero

private lemma exists_critEntropy_eq (Fcard N : ℕ) {D : ℝ} (hF : 1 ≤ Fcard) (hN : 2 ≤ N)
    (hD : 0 < D) (hbig : D < Real.log 2 + (1 / 2) * Real.log ((Fcard : ℝ) * N)) :
    ∃ q ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Real.binEntropy q + q * Real.log ((Fcard : ℝ) * N) = D := by
  let f : ℝ → ℝ := fun q ↦ Real.binEntropy q + q * Real.log ((Fcard : ℝ) * N)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
    (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).continuousOn
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  have hf1 : f (1 / 2) = Real.log 2 + (1 / 2) * Real.log ((Fcard : ℝ) * N) := by
    dsimp only [f]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  have hFN_gt1 : (1 : ℝ) < (Fcard : ℝ) * N := by
    have hF1 : (1 : ℝ) ≤ Fcard := by exact_mod_cast hF
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have _ : 0 < Real.log ((Fcard : ℝ) * N) := Real.log_pos hFN_gt1
  exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hf_cont
    ⟨by linarith [hf0, hD], by linarith [hf1, hbig]⟩

/-- Critical Shannon budget-saturating weight sequence $q_N \in (0, 1/2)$ solving
$H(Y^{(q_N)}_{F,N}) = \eta(q_N) + q_N \log(|F| N) = D$ for large $N$. -/
noncomputable def critSatQ (F : Finset ℤ) (D : ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ F.card ∧ 2 ≤ N ∧ 0 < D ∧
      D < Real.log 2 + (1 / 2) * Real.log ((F.card : ℝ) * N)
  then Classical.epsilon (fun q : ℝ ↦ q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    Real.binEntropy q + q * Real.log ((F.card : ℝ) * N) = D)
  else 1 / 4

/-- Definitional unfolding of `critSatQ`. -/
theorem critSatQ_def (F : Finset ℤ) (D : ℝ) (N : ℕ) :
    critSatQ F D N =
      if 1 ≤ F.card ∧ 2 ≤ N ∧ 0 < D ∧
          D < Real.log 2 + (1 / 2) * Real.log ((F.card : ℝ) * N)
      then Classical.epsilon (fun q : ℝ ↦ q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        Real.binEntropy q + q * Real.log ((F.card : ℝ) * N) = D)
      else 1 / 4 := by rfl

theorem critSatQ_mem_Ioo (F : Finset ℤ) (D : ℝ) (N : ℕ) :
    critSatQ F D N ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [critSatQ_def]; split_ifs with h
  · exact (Classical.epsilon_spec (exists_critEntropy_eq F.card N h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · constructor <;> norm_num

theorem critSatQ_mem_Ioo_one (F : Finset ℤ) (D : ℝ) (N : ℕ) :
    critSatQ F D N ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(critSatQ_mem_Ioo F D N).1, (critSatQ_mem_Ioo F D N).2.trans (by norm_num)⟩

private lemma tendsto_log_card_mul_atTop (F : Finset ℤ) (hF : F.Nonempty) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log ((F.card : ℝ) * N)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop
    (Nat.cast_pos.mpr hF.card_pos) tendsto_natCast_atTop_atTop)

private lemma log_card_mul_pos {F : Finset ℤ} (hF : F.Nonempty) {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log ((F.card : ℝ) * N) := by
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_pos (by nlinarith)

theorem eventually_critSatQ_eq (F : Finset ℤ) (hF : F.Nonempty) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ N ∧
      Real.binEntropy (critSatQ F D N) + critSatQ F D N * Real.log ((F.card : ℝ) * N) = D := by
  have hlog_atTop := tendsto_log_card_mul_atTop F hF
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ Real.log 2 + (1 / 2 : ℝ) * Real.log ((F.card : ℝ) * N))
      Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hlog_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (Filter.eventually_gt_atTop D)]
    with N hN2 hbig
  refine ⟨hN2, ?_⟩
  have hcond : 1 ≤ F.card ∧ 2 ≤ N ∧ 0 < D ∧
      D < Real.log 2 + (1 / 2) * Real.log ((F.card : ℝ) * N) :=
    ⟨hF.card_pos, hN2, hD, hbig⟩
  rw [critSatQ_def, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hcond)]
  exact (Classical.epsilon_spec (exists_critEntropy_eq F.card N hF.card_pos hN2 hD hbig)).2

private lemma eventually_renyiEntropy_one_critSatQ_le {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (hN : 1 ≤ N),
      renyiEntropy 1 (separatedBlockPMF F hF B hN (critSatQ_mem_Ioo_one F D N).1.le
        (critSatQ_mem_Ioo_one F D N).2.le) ≤ ENNReal.ofReal D := by
  filter_upwards [eventually_critSatQ_eq F hF hD] with N ⟨_, hsat⟩ hN
  have hfin : InformationTheory.pmfShannonEntropy
      (separatedBlockPMF F hF B hN (critSatQ_mem_Ioo_one F D N).1.le
        (critSatQ_mem_Ioo_one F D N).2.le) ≠ ⊤ :=
    pmfShannonEntropy_separatedBlockPMF_ne_top hh hF hFM hB hN _ _
  rw [renyiEntropy_one, ← ENNReal.ofReal_toReal hfin,
    toReal_pmfShannonEntropy_separatedBlockPMF hh hF hFM hB hN _ _, hsat]

private lemma tendsto_critSatQ_zero (F : Finset ℤ) (hF : F.Nonempty) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto (critSatQ F D) Filter.atTop (nhds 0) := by
  have hub_lim : Filter.Tendsto (fun N : ℕ ↦ D / Real.log ((F.card : ℝ) * N))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_card_mul_atTop F hF)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · exact Eventually.of_forall fun N ↦ (critSatQ_mem_Ioo F D N).1.le
  · filter_upwards [eventually_critSatQ_eq F hF hD] with N ⟨hN2, hsat⟩
    rcases critSatQ_mem_Ioo_one F D N with ⟨hq0, hq1⟩
    have hlog_pos : 0 < Real.log ((F.card : ℝ) * N) := log_card_mul_pos hF hN2
    have hbin_nn : 0 ≤ Real.binEntropy (critSatQ F D N) := Real.binEntropy_nonneg hq0.le hq1.le
    exact (le_div_iff₀ hlog_pos).mpr (by linarith)

private lemma tendsto_critSatQ_mul_log (F : Finset ℤ) (hF : F.Nonempty) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto (fun N : ℕ ↦ critSatQ F D N * Real.log ((F.card : ℝ) * N))
      Filter.atTop (nhds D) := by
  have hbin_lim : Filter.Tendsto (fun N : ℕ ↦ Real.binEntropy (critSatQ F D N))
      Filter.atTop (nhds 0) := by
    have hct := Real.binEntropy_continuous.continuousAt (x := 0) |>.tendsto
    rw [Real.binEntropy_zero] at hct
    exact hct.comp (tendsto_critSatQ_zero F hF hD)
  have hsub := (tendsto_const_nhds (x := D)).sub hbin_lim
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_critSatQ_eq F hF hD] with N ⟨_, hsat⟩
  linarith

private lemma realRenyiMoment_separatedBlockPMF_ge_heavy {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα : 1 < α) :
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

private lemma tendsto_listSidonDeficit_critSatQ_div {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hFnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    {α D : ℝ} (hα : 1 ≤ α) (hD : 0 < D) :
    ∃ K_F > 0, Filter.Tendsto
      (fun N : ℕ ↦
        (if hN : 1 ≤ N then
          listSidonDeficit g α h (separatedBlockPMF F hF B hN (critSatQ_mem_Ioo_one F D N).1.le
            (critSatQ_mem_Ioo_one F D N).2.le) else 0) /
        (K_F * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
          (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α))))
      Filter.atTop (nhds 1) := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hlog_atTop := tendsto_log_card_mul_atTop F hF
  have hqL_lim := tendsto_critSatQ_mul_log F hF hD
  have hqL_div : Filter.Tendsto (fun N : ℕ ↦ critSatQ F D N * Real.log ((F.card : ℝ) * N) / D)
      Filter.atTop (nhds 1) := by
    simpa [div_self hD.ne'] using hqL_lim.div_const D
  rcases eq_or_lt_of_le hα with rfl | hα1
  · have hsplit_pos : 0 < splitShannonDeficit g h F :=
      (splitShannonDeficit_pos_iff hg h F).mpr hFnot
    let K_F : ℝ := splitShannonDeficit g h F * D ^ h / (F.card : ℝ) ^ h
    have hK_pos : 0 < K_F := by positivity
    refine ⟨K_F, hK_pos, ?_⟩
    have hpow_lim : Filter.Tendsto
        (fun N : ℕ ↦ (critSatQ F D N * Real.log ((F.card : ℝ) * N) / D) ^ h)
        Filter.atTop (nhds 1) := by
      simpa using hqL_div.pow h
    refine hpow_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log ((F.card : ℝ) * N) := log_card_mul_pos hF hN2
    simp only [hN1, ↓reduceDIte]
    rw [listSidonDeficit_one_separatedBlockPMF_eq_div hh hg hF hFM hFh1 hB hN1 _ _, mul_one]
    have hNpow : (N : ℝ) ^ (-((h : ℝ) - 1)) = ((N : ℝ) ^ (h - 1))⁻¹ := by
      rw [Real.rpow_neg hN_pos.le, show (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one], Real.rpow_natCast]
    have hLpow : (Real.log ((F.card : ℝ) * N)) ^ (-(h : ℝ)) =
        ((Real.log ((F.card : ℝ) * N)) ^ h)⁻¹ := by
      rw [Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
    rw [hNpow, hLpow]
    dsimp only [K_F]
    rw [div_pow, mul_pow]
    set L_N : ℝ := Real.log ((F.card : ℝ) * N)
    have hFne : (F.card : ℝ) ≠ 0 := hF_pos.ne'
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hLne : L_N ≠ 0 := hlog_pos.ne'
    have hsp_ne : splitShannonDeficit g h F ≠ 0 := hsplit_pos.ne'
    field_simp [hFne, hNne, hLne, hD.ne', hsp_ne]
  · have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hhα_pos : 0 < (h : ℝ) * α := by nlinarith
    have hs_pos : 0 < (h : ℝ) * α - 1 := by nlinarith
    have hα0 : 0 < α := zero_lt_one.trans hα1
    have hsplit_pos : 0 < splitMomentDeficit g α h F :=
      (splitMomentDeficit_pos_iff hg hα0 hα1.ne' h F).mpr hFnot
    let K_F : ℝ := splitMomentDeficit g α h F * D ^ ((h : ℝ) * α) /
      ((α - 1) * (F.card : ℝ) ^ ((h : ℝ) * α))
    have hK_pos : 0 < K_F := div_pos (mul_pos hsplit_pos (Real.rpow_pos_of_pos hD _))
      (mul_pos (sub_pos.mpr hα1) (Real.rpow_pos_of_pos hF_pos _))
    refine ⟨K_F, hK_pos, ?_⟩
    let M_fn : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
      realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN
        (critSatQ_mem_Ioo_one F D N).1.le (critSatQ_mem_Ioo_one F D N).2.le) h)
      else 1
    have hM_lim : Filter.Tendsto M_fn Filter.atTop (nhds 1) := by
      have hlb : Filter.Tendsto (fun N : ℕ ↦ (1 - critSatQ F D N) ^ ((h : ℝ) * α))
          Filter.atTop (nhds 1) := by
        have h0 : (1 - (0 : ℝ)) ^ ((h : ℝ) * α) = 1 := by simp
        have hct := (Real.continuous_rpow_const (q := (h : ℝ) * α) hhα_pos.le).continuousAt
          (x := 1 - (0 : ℝ)) |>.tendsto
        rw [h0] at hct
        exact hct.comp (tendsto_const_nhds.sub (tendsto_critSatQ_zero F hF hD))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        dsimp only [M_fn]; simp only [hN1, ↓reduceDIte]
        exact realRenyiMoment_separatedBlockPMF_ge_heavy hh hF hFM hB hN1 _ _ hα1
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        dsimp only [M_fn]; simp only [hN1, ↓reduceDIte]
        rw [realRenyiMoment_def]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (renyiMoment_le_one_of_one_lt _ hα1)
    let R_fn : ℕ → ℝ := fun N ↦ (N : ℝ) * (critSatQ F D N / ((F.card : ℝ) * N)) ^ ((h : ℝ) * α) *
      splitMomentDeficit g α h F
    have hR_factor : ∀ᶠ N : ℕ in Filter.atTop,
        R_fn N / (splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α) *
          D ^ ((h : ℝ) * α) * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
          (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α))) =
        (critSatQ F D N * Real.log ((F.card : ℝ) * N) / D) ^ ((h : ℝ) * α) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hL_pos : 0 < Real.log ((F.card : ℝ) * N) := log_card_mul_pos hF hN2
      have hq_pos : 0 < critSatQ F D N := (critSatQ_mem_Ioo F D N).1
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos hN_pos
      have hq_eq : critSatQ F D N / ((F.card : ℝ) * N) =
          (critSatQ F D N * Real.log ((F.card : ℝ) * N)) /
            ((F.card : ℝ) * N * Real.log ((F.card : ℝ) * N)) := by
        field_simp [hL_pos.ne']
      dsimp only [R_fn]
      rw [hq_eq, Real.div_rpow (mul_nonneg hq_pos.le hL_pos.le) (mul_pos hFN_pos hL_pos).le,
        Real.mul_rpow (mul_nonneg hF_pos.le hN_pos.le) hL_pos.le,
        Real.mul_rpow hF_pos.le hN_pos.le,
        Real.rpow_neg hN_pos.le, Real.rpow_neg hL_pos.le,
        Real.div_rpow (mul_nonneg hq_pos.le hL_pos.le) hD.le,
        Real.rpow_sub hN_pos, Real.rpow_one]
      set L_N : ℝ := Real.log ((F.card : ℝ) * N)
      have hNpow_ne : (N : ℝ) ^ ((h : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hFpow_ne : (F.card : ℝ) ^ ((h : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hF_pos _).ne'
      have hLpow_ne : L_N ^ ((h : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      have hDpow_ne : D ^ ((h : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
      have hsp_ne : splitMomentDeficit g α h F ≠ 0 := hsplit_pos.ne'
      field_simp [hNpow_ne, hFpow_ne, hLpow_ne, hDpow_ne, hsp_ne, hN_pos.ne']
    have hR_lim : Filter.Tendsto R_fn Filter.atTop (nhds 0) := by
      have hN_lim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((h : ℝ) * α - 1)))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hs_pos).comp tendsto_natCast_atTop_atTop
      have hL_lim : Filter.Tendsto (fun N : ℕ ↦ (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α)))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hhα_pos).comp hlog_atTop
      have hqLD_pow : Filter.Tendsto
          (fun N : ℕ ↦ (critSatQ F D N * Real.log ((F.card : ℝ) * N) / D) ^ ((h : ℝ) * α))
          Filter.atTop (nhds 1) := by
        have hct := (Real.continuous_rpow_const hhα_pos.le).continuousAt (x := 1) |>.tendsto
        rw [Real.one_rpow] at hct; exact hct.comp hqL_div
      have hconst : Filter.Tendsto (fun _ : ℕ ↦
          splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α) * D ^ ((h : ℝ) * α))
          Filter.atTop (nhds _) := tendsto_const_nhds
      have h0 := hqLD_pow.mul ((hconst.mul hN_lim).mul hL_lim)
      simp only [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [hR_factor, Filter.eventually_ge_atTop 2] with N hfac hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hden_ne : splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α) *
          D ^ ((h : ℝ) * α) * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
          (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α)) ≠ 0 := by
        have hL_pos := log_card_mul_pos hF hN2
        positivity
      rw [← hfac, div_mul_cancel₀ _ hden_ne]
    have hu_lim : Filter.Tendsto (fun N : ℕ ↦ R_fn N / M_fn N) Filter.atTop (nhds 0) := by
      have hd := hR_lim.div hM_lim one_ne_zero
      rw [zero_div] at hd
      exact hd.congr fun _ ↦ rfl
    have hu_pos : ∀ᶠ N : ℕ in Filter.atTop, R_fn N / M_fn N ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hM_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN1 hM
      have hq_pos : 0 < critSatQ F D N := (critSatQ_mem_Ioo F D N).1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hR_pos : 0 < R_fn N := by dsimp only [R_fn]; positivity
      have hM_gt : 1 / 2 < M_fn N := hM
      exact (div_pos hR_pos (by linarith)).ne'
    have hlog_u : Filter.Tendsto (fun N : ℕ ↦ Real.log (1 + R_fn N / M_fn N) / (R_fn N / M_fn N))
        Filter.atTop (nhds 1) :=
      tendsto_log_one_add_div'.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_pos⟩)
    have hqLD_pow : Filter.Tendsto
        (fun N : ℕ ↦ (critSatQ F D N * Real.log ((F.card : ℝ) * N) / D) ^ ((h : ℝ) * α))
        Filter.atTop (nhds 1) := by
      have hct := (Real.continuous_rpow_const hhα_pos.le).continuousAt (x := 1) |>.tendsto
      rw [Real.one_rpow] at hct; exact hct.comp hqL_div
    have hmain := (hlog_u.div hM_lim one_ne_zero).mul hqLD_pow
    rw [div_one, mul_one] at hmain
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hR_factor,
      hM_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN2 hfac hM
    have hN1 : 1 ≤ N := by omega
    have hM_gt : 1 / 2 < M_fn N := hM
    have hM_pos : 0 < M_fn N := by linarith
    have hq_pos : 0 < critSatQ F D N := (critSatQ_mem_Ioo F D N).1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hL_pos : 0 < Real.log ((F.card : ℝ) * N) := log_card_mul_pos hF hN2
    have hR_pos : 0 < R_fn N := by dsimp only [R_fn]; positivity
    have hM_eq : realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN1
        (critSatQ_mem_Ioo_one F D N).1.le (critSatQ_mem_Ioo_one F D N).2.le) h) = M_fn N := by
      dsimp only [M_fn]; simp only [hN1, ↓reduceDIte]
    simp only [hN1, ↓reduceDIte]
    rw [listSidonDeficit_separatedBlockPMF hh hg hF hFM hFh1 hB hN1 _ _ hα0 hα1.ne', hM_eq,
      ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt_of_gt hα1 hlt)]
    have hden_eq : M_fn N - (-1) * (N : ℝ) * (critSatQ F D N / ((F.card : ℝ) * N)) ^
        ((h : ℝ) * α) * splitMomentDeficit g α h F = M_fn N + R_fn N := by
      dsimp only [R_fn]; ring
    rw [hden_eq, Real.log_div hM_pos.ne' (add_pos hM_pos hR_pos).ne']
    have hlog_sub : Real.log (M_fn N) - Real.log (M_fn N + R_fn N) =
        -Real.log (1 + R_fn N / M_fn N) := by
      rw [show 1 + R_fn N / M_fn N = (M_fn N + R_fn N) / M_fn N by
        field_simp [hM_pos.ne'], Real.log_div (add_pos hM_pos hR_pos).ne' hM_pos.ne']
      ring
    have hinv_neg : (1 - α)⁻¹ = -(α - 1)⁻¹ := by
      rw [← inv_neg, show -(α - 1) = 1 - α by ring]
    rw [hlog_sub, hinv_neg, neg_mul_neg, ← hfac]
    set P_N : ℝ := splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α) *
      D ^ ((h : ℝ) * α) * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
      (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α))
    have hP_pos : 0 < P_N := mul_pos (mul_pos (mul_pos (div_pos hsplit_pos
      (Real.rpow_pos_of_pos hF_pos _)) (Real.rpow_pos_of_pos hD _))
      (Real.rpow_pos_of_pos hN_pos _)) (Real.rpow_pos_of_pos hL_pos _)
    have hK_eq : K_F * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
        (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α)) = (α - 1)⁻¹ * P_N := by
      dsimp only [K_F, P_N]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hK_eq]
    change (Real.log (1 + R_fn N / M_fn N) / (R_fn N / M_fn N) / M_fn N) * (R_fn N / P_N) =
      (α - 1)⁻¹ * Real.log (1 + R_fn N / M_fn N) / ((α - 1)⁻¹ * P_N)
    set Llog : ℝ := Real.log (1 + R_fn N / M_fn N)
    field_simp [(sub_pos.mpr hα1).ne', hM_pos.ne', hR_pos.ne', hP_pos.ne']

private lemma exists_Ioo_le_extremalListStabilityZ_mul_log_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α D a : ℝ} (hα : 1 ≤ α) (hD : 0 < D) (ha : a < ((h : ℝ) * α - 1) * D) :
    ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      a < extremalListStabilityZ g α 1 D h C * Real.log (1 / C) := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hs_pos : 0 < (h : ℝ) * α - 1 := by nlinarith
  have hhα_pos : 0 < (h : ℝ) * α := by nlinarith
  let L : ℝ := ((h : ℝ) * α - 1) * D
  have hL_pos : 0 < L := mul_pos hs_pos hD
  have hγ_lim : Filter.Tendsto (fun i ↦ blockDeletionFrac h g (Int.boseChowlaSeq h i) * L)
      Filter.atTop (nhds L) := by
    have hfrac : Filter.Tendsto (fun i ↦ blockDeletionFrac h g (Int.boseChowlaSeq h i))
        Filter.atTop (nhds 1) := by
      simpa [blockDeletionFrac_def] using
        tendsto_const_nhds.sub (tendsto_maxSidonSubcard_div_card_boseChowlaSeq hh hg)
    simpa using hfrac.mul_const L
  have hpick : ∀ᶠ i in Filter.atTop,
      1 ≤ (Int.boseChowlaSeq h i).card ∧
      0 < blockDeletionFrac h g (Int.boseChowlaSeq h i) ∧
      a < blockDeletionFrac h g (Int.boseChowlaSeq h i) * L := by
    filter_upwards [(Int.tendsto_card_boseChowlaSeq hh).eventually (Filter.eventually_ge_atTop 1),
      (hγ_lim.eventually (Ioi_mem_nhds ha)),
      (hγ_lim.eventually (Ioi_mem_nhds hL_pos))] with i hi1 hi2 hi3
    refine ⟨hi1, ?_, hi2⟩
    exact pos_of_mul_pos_left hi3 hL_pos.le
  obtain ⟨i, hi_card, hγ_pos, hγL⟩ := hpick.exists
  let F : Finset ℤ := Int.boseChowlaSeq h i
  have hF : F.Nonempty := Finset.card_pos.mp hi_card
  obtain ⟨M, _, hFM⟩ := Int.mem_boseChowlaSeq_Icc hh i
  have hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1 :=
    Int.isAddSidonOfOrder_boseChowlaSeq hh i
  have hFnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g :=
    (blockDeletionFrac_pos_iff_not_isAddSidonOfOrder hg hF).mp hγ_pos
  let B : ℤ := (h * M : ℤ) + 1
  have hB : (h * M : ℤ) < B := by linarith
  let C_fn : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then
    listSidonDeficit g α h (separatedBlockPMF F hF B hN
      (critSatQ_mem_Ioo_one F D N).1.le (critSatQ_mem_Ioo_one F D N).2.le) else 0
  obtain ⟨K_F, hK_pos, hC_rat⟩ :=
    tendsto_listSidonDeficit_critSatQ_div hh hg hF hFM hFh1 hFnot hB hα hD
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hlog_atTop := tendsto_log_card_mul_atTop F hF
  let b_fn : ℕ → ℝ := fun N ↦ K_F * (N : ℝ) ^ (-((h : ℝ) * α - 1)) *
    (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α))
  have hb_lim0 : Filter.Tendsto b_fn Filter.atTop (nhds 0) := by
    have hN0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((h : ℝ) * α - 1)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hs_pos).comp tendsto_natCast_atTop_atTop
    have hL0 : Filter.Tendsto (fun N : ℕ ↦ (Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hhα_pos).comp hlog_atTop
    simpa [b_fn] using (tendsto_const_nhds.mul hN0).mul hL0
  have hC_lim0 : Filter.Tendsto C_fn Filter.atTop (nhds 0) := by
    have hm := hC_rat.mul hb_lim0
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hL_pos := log_card_mul_pos hF hN2
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    exact div_mul_cancel₀ _ hb_pos.ne'
  have hC_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < C_fn N := by
    filter_upwards [Filter.eventually_ge_atTop 2, hC_rat.eventually (Ioi_mem_nhds zero_lt_one)]
      with N hN2 hrat
    have hL_pos := log_card_mul_pos hF hN2
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    exact (div_pos_iff_of_pos_right hb_pos).mp hrat
  have hC_succ : Filter.Tendsto (fun N : ℕ ↦ C_fn (N + 1) / C_fn N) Filter.atTop (nhds 1) := by
    have hb_succ : Filter.Tendsto (fun N : ℕ ↦ b_fn (N + 1) / b_fn N) Filter.atTop (nhds 1) := by
      have hNr : Filter.Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) / N) ^ (-((h : ℝ) * α - 1)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
          have ha := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          rwa [add_zero] at ha
        have hct : ContinuousAt (fun x : ℝ ↦ x ^ (-((h : ℝ) * α - 1))) 1 :=
          continuousAt_id.rpow_const (Or.inl one_ne_zero)
        have hct' := hct.tendsto
        rw [Real.one_rpow] at hct'
        refine (hct'.comp h1).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        dsimp only [Function.comp_def]
        congr 1; push_cast; field_simp [hN_ne]
      have hLr : Filter.Tendsto
          (fun N : ℕ ↦ (Real.log ((F.card : ℝ) * ((N + 1 : ℕ) : ℝ)) /
            Real.log ((F.card : ℝ) * N)) ^ (-((h : ℝ) * α)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto
            (fun N : ℕ ↦ Real.log ((F.card : ℝ) * ((N + 1 : ℕ) : ℝ)) /
              Real.log ((F.card : ℝ) * N))
            Filter.atTop (nhds 1) := by
          have hlog_step : Filter.Tendsto
              (fun N : ℕ ↦ Real.log (((N + 1 : ℕ) : ℝ) / N)) Filter.atTop (nhds 0) := by
            have h1' : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹)
                Filter.atTop (nhds 1) := by
              have ha := (tendsto_const_nhds (x := (1 : ℝ))).add
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
              rwa [add_zero] at ha
            have hct := (Real.continuousAt_log one_ne_zero).tendsto
            rw [Real.log_one] at hct
            refine (hct.comp h1').congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
            have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
            dsimp only [Function.comp_def]
            congr 1; push_cast; field_simp [hN_ne]
          have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_step.div_atTop hlog_atTop)
          rw [add_zero] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
          have hL_ne : Real.log ((F.card : ℝ) * N) ≠ 0 := (log_card_mul_pos hF hN2).ne'
          have hprod : (F.card : ℝ) * ((N + 1 : ℕ) : ℝ) =
              ((F.card : ℝ) * N) * (((N + 1 : ℕ) : ℝ) / N) := by
            field_simp [hN_pos.ne']
          rw [hprod, Real.log_mul (mul_pos hF_pos hN_pos).ne'
            (div_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) hN_pos).ne',
            add_div, div_self hL_ne]
        have hct : ContinuousAt (fun x : ℝ ↦ x ^ (-((h : ℝ) * α))) 1 :=
          continuousAt_id.rpow_const (Or.inl one_ne_zero)
        have hct' := hct.tendsto
        rw [Real.one_rpow] at hct'
        exact hct'.comp h1
      have hmul := hNr.mul hLr
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hL_pos := log_card_mul_pos hF hN2
      have hL1_pos := log_card_mul_pos hF (by omega : 2 ≤ N + 1)
      dsimp only [b_fn]
      rw [Real.div_rpow hN1_pos.le hN_pos.le, Real.div_rpow hL1_pos.le hL_pos.le]
      field_simp [hK_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne',
        (Real.rpow_pos_of_pos hL_pos _).ne']
    have hcomb := ((hC_rat.comp (tendsto_add_atTop_nat 1)).div hC_rat one_ne_zero).mul hb_succ
    rw [div_one, mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hC_pos,
      ((tendsto_add_atTop_nat 1).eventually hC_pos)] with N hN2 hCN hCN1
    have hL_pos := log_card_mul_pos hF hN2
    have hL1_pos := log_card_mul_pos hF (by omega : 2 ≤ N + 1)
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    have hb1_pos : 0 < b_fn (N + 1) := by dsimp only [b_fn]; positivity
    change (C_fn (N + 1) / b_fn (N + 1)) / (C_fn N / b_fn N) * (b_fn (N + 1) / b_fn N) =
      C_fn (N + 1) / C_fn N
    field_simp [hb_pos.ne', hb1_pos.ne', hCN.ne']
  have hlogC_lim : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (1 / C_fn N) / Real.log ((F.card : ℝ) * N))
      Filter.atTop (nhds ((h : ℝ) * α - 1)) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ Real.log (C_fn N / b_fn N) / Real.log ((F.card : ℝ) * N))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hC_rat
      rw [Real.log_one] at h0
      exact h0.div_atTop hlog_atTop
    have h2 : Filter.Tendsto (fun N : ℕ ↦ Real.log K_F / Real.log ((F.card : ℝ) * N))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h3 : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log ((F.card : ℝ) * N))
        Filter.atTop (nhds 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Real.log F.card)).div_atTop hlog_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hL_ne := (log_card_mul_pos hF hN2).ne'
      rw [Real.log_mul hF_pos.ne' hN_pos.ne'] at hL_ne ⊢
      field_simp [hL_ne]; ring
    have h4 : Filter.Tendsto
        (fun N : ℕ ↦ Real.log (Real.log ((F.card : ℝ) * N)) / Real.log ((F.card : ℝ) * N))
        Filter.atTop (nhds 0) :=
      (Real.isLittleO_log_id_atTop.comp_tendsto hlog_atTop).tendsto_div_nhds_zero
    have hcomb := ((((tendsto_const_nhds (x := (0 : ℝ))).sub h1).sub h2).add
      (h3.const_mul ((h : ℝ) * α - 1))).add (h4.const_mul ((h : ℝ) * α))
    rw [sub_zero, sub_zero, zero_add, mul_one, mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hC_pos] with N hN2 hCN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hL_pos := log_card_mul_pos hF hN2
    have hb_pos : 0 < b_fn N := by dsimp only [b_fn]; positivity
    have hC_eq : 1 / C_fn N =
        ((C_fn N / b_fn N)⁻¹ * K_F⁻¹) * ((N : ℝ) ^ ((h : ℝ) * α - 1) *
          (Real.log ((F.card : ℝ) * N)) ^ ((h : ℝ) * α)) := by
      dsimp only [b_fn]
      rw [Real.rpow_neg hN_pos.le, Real.rpow_neg hL_pos.le]
      field_simp [hCN.ne', hb_pos.ne', hK_pos.ne']
    set L_N : ℝ := Real.log ((F.card : ℝ) * N)
    have hlog_num : Real.log (1 / C_fn N) =
        -Real.log (C_fn N / b_fn N) - Real.log K_F +
          ((h : ℝ) * α - 1) * Real.log N + ((h : ℝ) * α) * Real.log L_N := by
      rw [hC_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos hN_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne',
        Real.log_inv, Real.log_inv, Real.log_rpow hN_pos, Real.log_rpow hL_pos]
      ring
    change 0 - Real.log (C_fn N / b_fn N) / L_N - Real.log K_F / L_N +
        ((h : ℝ) * α - 1) * (Real.log N / L_N) + ((h : ℝ) * α) * (Real.log L_N / L_N) =
      Real.log (1 / C_fn N) / L_N
    rw [hlog_num]
    field_simp [hL_pos.ne']; ring
  have hprod_lim : Filter.Tendsto
      (fun N : ℕ ↦ blockDeletionFrac h g F *
        (critSatQ F D N * (Real.log (1 / C_fn N) - Real.log 2)))
      Filter.atTop (nhds (blockDeletionFrac h g F * L)) := by
    have hqL_lim := tendsto_critSatQ_mul_log F hF hD
    have hq_lim := tendsto_critSatQ_zero F hF hD
    have hmain := (hqL_lim.mul hlogC_lim).sub
      (hq_lim.const_mul (Real.log 2) |>.congr fun N ↦ mul_comm _ _)
    rw [mul_zero, sub_zero] at hmain
    have hm := hmain.const_mul (blockDeletionFrac h g F)
    have hL_comm : D * ((h : ℝ) * α - 1) = L := by dsimp only [L]; ring
    rw [hL_comm] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hL_ne := (log_card_mul_pos hF hN2).ne'
    field_simp [hL_ne]
  have hgood : ∀ᶠ N : ℕ in Filter.atTop,
      2 ≤ N ∧
      0 < C_fn N ∧
      C_fn N < 1 / 2 ∧
      1 / 2 ≤ C_fn (N + 1) / C_fn N ∧
      (∀ (hN : 1 ≤ N), renyiEntropy 1 (separatedBlockPMF F hF B hN
        (critSatQ_mem_Ioo_one F D N).1.le (critSatQ_mem_Ioo_one F D N).2.le) ≤
          ENNReal.ofReal D) ∧
      a < blockDeletionFrac h g F * (critSatQ F D N * (Real.log (1 / C_fn N) - Real.log 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hC_pos,
      hC_lim0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hC_succ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_renyiEntropy_one_critSatQ_le hh hF hFM hB hD,
      hprod_lim.eventually (Ioi_mem_nhds hγL)] with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4.le, h5, h6⟩
  rw [Filter.eventually_atTop] at hgood
  obtain ⟨N₀, hN₀⟩ := hgood
  have hN₀_spec := hN₀ N₀ le_rfl
  refine ⟨C_fn N₀, hN₀_spec.2.1, fun C hC ↦ ?_⟩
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
  obtain ⟨_, hCN_pos, _, _, hbud, hval⟩ := hN₀ N hN_ge
  obtain ⟨_, hCNm1_pos, _, hrat_m1, _, _⟩ := hN₀ (N - 1) hNm1_ge
  rw [show (N - 1) + 1 = N by omega] at hrat_m1
  have hC_half : C / 2 ≤ C_fn N := by
    have hle := (le_div_iff₀ hCNm1_pos).mp hrat_m1
    linarith
  have hC_lt1 : C < 1 := hC_lt.trans (hN₀_spec.2.2.1.trans (by norm_num))
  have hlog_ge : Real.log (1 / C_fn N) - Real.log 2 ≤ Real.log (1 / C) := by
    have hdiv_le : 1 / C_fn N ≤ 2 / C := by
      rw [div_le_div_iff₀ hCN_pos hC0]; linarith
    have hlog := Real.log_le_log (one_div_pos.mpr hCN_pos) hdiv_le
    rw [show (2 : ℝ) / C = 2 * (1 / C) by ring,
      Real.log_mul (by norm_num) (one_div_pos.mpr hC0).ne'] at hlog
    linarith
  have hN1 : 1 ≤ N := by omega
  let Y_N := separatedBlockPMF F hF B hN1 (critSatQ_mem_Ioo_one F D N).1.le
    (critSatQ_mem_Ioo_one F D N).2.le
  have hwd : RenyiDeficitWellDefined α h Y_N :=
    renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN1 _ _ (zero_lt_one.trans_le hα)
  have hdef_le : listSidonDeficit g α h Y_N ≤ C := by
    have hceq : listSidonDeficit g α h Y_N = C_fn N := by
      dsimp only [C_fn, Y_N]; simp only [hN1, ↓reduceDIte]
    exact hceq ▸ hCN_le
  have hstab : sidonDeletionCost g h Y_N ≤ extremalListStabilityZ g α 1 D h C := by
    rw [extremalListStabilityZ_def]
    exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      ⟨Y_N, hwd, hdef_le, hbud hN1, rfl⟩
  have hcost : sidonDeletionCost g h Y_N = blockDeletionFrac h g F * critSatQ F D N := by
    rw [sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac hh hg hF hFM hFh1 hB hN1 _ _]
    ring
  have hlogC_pos : 0 < Real.log (1 / C) := Real.log_pos ((one_lt_div hC0).mpr hC_lt1)
  have hq_pos : 0 < critSatQ F D N := (critSatQ_mem_Ioo F D N).1
  calc a < blockDeletionFrac h g F *
        (critSatQ F D N * (Real.log (1 / C_fn N) - Real.log 2)) := hval
    _ = (blockDeletionFrac h g F * critSatQ F D N) *
        (Real.log (1 / C_fn N) - Real.log 2) := by ring
    _ ≤ (blockDeletionFrac h g F * critSatQ F D N) * Real.log (1 / C) :=
      mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hγ_pos.le hq_pos.le)
    _ = sidonDeletionCost g h Y_N * Real.log (1 / C) := by rw [← hcost]
    _ ≤ extremalListStabilityZ g α 1 D h C * Real.log (1 / C) :=
      mul_le_mul_of_nonneg_right hstab hlogC_pos.le

/-- Sharp critical Shannon limit over `ℤ`:
$\Phi^{\mathbb{Z},[g]}_{\alpha,1,D,h}(C) \log(1/C) \to (h\alpha - 1)D$ as $C \to 0^+$. -/
theorem tendsto_extremalListStabilityZ_mul_log_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α D : ℝ} (hα : 1 ≤ α) (hD : 0 < D) :
    Filter.Tendsto (fun C ↦ extremalListStabilityZ g α 1 D h C * Real.log (1 / C))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D)) := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hhα : 1 < (h : ℝ) * α := by nlinarith
  have hL_pos : 0 < ((h : ℝ) * α - 1) * D := mul_pos (sub_pos.mpr hhα) hD
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨C₀, hC₀, hlb⟩ := exists_Ioo_le_extremalListStabilityZ_mul_log_one hh hg hα hD ha
    filter_upwards [Ioo_mem_nhdsGT hC₀] with C hC
    exact hlb C hC
  · let ε : ℝ := (b - ((h : ℝ) * α - 1) * D) / (2 * (((h : ℝ) * α - 1) * D))
    have hε : 0 < ε := div_pos (sub_pos.mpr hb) (mul_pos zero_lt_two hL_pos)
    obtain ⟨C₀, hC₀, hub⟩ := exists_Ioo_extremalListStability_mul_log_le_of_shannon
      (by omega : 1 ≤ h) hα hhα hD.le hε
    filter_upwards [Ioo_mem_nhdsGT hC₀.1] with C hC
    have hC1 : C < 1 := hC.2.trans hC₀.2
    have hlog_pos : 0 < Real.log (1 / C) := Real.log_pos ((one_lt_div hC.1).mpr hC1)
    have hZ_le := mul_le_mul_of_nonneg_right
      (extremalListStabilityZ_le_extremalListStability g α 1 D h C) hlog_pos.le
    have hle := hZ_le.trans (hub hC hg)
    have hlt_b : (1 + ε) * (((h : ℝ) * α - 1) * D) < b := by
      dsimp only [ε]
      field_simp [hL_pos.ne']; linarith
    exact hle.trans_lt hlt_b

/-- Sharp critical Shannon limit over all abelian groups:
$\Phi^{[g]}_{\alpha,1,D,h}(C) \log(1/C) \to (h\alpha - 1)D$ as $C \to 0^+$. -/
theorem tendsto_extremalListStability_mul_log_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α D : ℝ} (hα : 1 ≤ α) (hD : 0 < D) :
    Filter.Tendsto (fun C ↦ extremalListStability g α 1 D h C * Real.log (1 / C))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((h : ℝ) * α - 1) * D)) := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hhα : 1 < (h : ℝ) * α := by nlinarith
  have hL_pos : 0 < ((h : ℝ) * α - 1) * D := mul_pos (sub_pos.mpr hhα) hD
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨C₀, hC₀, hlb⟩ := exists_Ioo_le_extremalListStabilityZ_mul_log_one hh hg hα hD ha
    filter_upwards [Ioo_mem_nhdsGT hC₀, Ioo_mem_nhdsGT zero_lt_one] with C hC hC01
    have hlog_pos : 0 < Real.log (1 / C) := Real.log_pos ((one_lt_div hC01.1).mpr hC01.2)
    exact (hlb C hC).trans_le (mul_le_mul_of_nonneg_right
      (extremalListStabilityZ_le_extremalListStability g α 1 D h C) hlog_pos.le)
  · let ε : ℝ := (b - ((h : ℝ) * α - 1) * D) / (2 * (((h : ℝ) * α - 1) * D))
    have hε : 0 < ε := div_pos (sub_pos.mpr hb) (mul_pos zero_lt_two hL_pos)
    obtain ⟨C₀, hC₀, hub⟩ := exists_Ioo_extremalListStability_mul_log_le_of_shannon
      (by omega : 1 ≤ h) hα hhα hD.le hε
    filter_upwards [Ioo_mem_nhdsGT hC₀.1] with C hC
    have hlt_b : (1 + ε) * (((h : ℝ) * α - 1) * D) < b := by
      dsimp only [ε]; field_simp [hL_pos.ne']; linarith
    exact (hub hC hg).trans_lt hlt_b

end CriticalShannonRegime

end Papers.arxiv_2609_23922
end
