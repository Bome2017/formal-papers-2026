module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.Coupling
public import Papers.arxiv_2609_31127.GammaAndBinomial

import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Potter Rate API, Hill Spacing Bound, and Gamma Filter Deviations

Formalizes the Potter rate bounds (`\label{lem:potter-rewritten}`), the deterministic Hill-spacing
sandwich (`\label{lem:hill-bound}`), and filter-parameterized Gamma moderate- and
bounded-deviation lower bounds for Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart,
*Large and Moderate Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`),
under standard Lean axioms.

## Main declarations

* `potterSet`, `potterRate_eq_sInf`, `potterRate_nonneg`, `potterRate_antitone`,
  `potterSet_nonempty_and_potterRate_tendsto_of_measurable`,
  `potterSet_nonempty_and_tendsto_potterRate`, `potterRate_bounds` (`\label{lem:potter-rewritten}`).
* `renyiHillStat`, `lem_hill_bound` (`\label{lem:hill-bound}`).
* `tendsto_inv_mul_sq_log_gammaMeasure_along`, `eventually_gammaMeasure_real_gt_ge_exp_rateFun`,
  `eventually_gammaMeasure_real_lt_ge_exp_rateFun`, `liminf_inv_mul_rateFun_log_gammaMeasure_gt`,
  `liminf_inv_mul_rateFun_log_gammaMeasure_lt`: filter-parameterized Gamma moderate- and
  bounded-deviation lower bounds.
* `tendsto_mul_sq_atTop_iff_tendsto_inv_sqrt_div_zero`,
  `tendsto_mul_sq_atTop_iff_tendsto_rpow_div_zero`, `tendsto_rateFun_signed_div_of_bounded`,
  `prob_rvLaw_hillStatFin_eq_renyi`, `expMeasure_renyiOrderDec_lt_eq`.

## Source correspondence

Corresponds to `body.tex`: L176–190 (`\label{lem:potter-rewritten}`)
and L223–248 (`\label{lem:hill-bound}`), together with the Gamma moderate/large-deviation lower
bounds and Rényi transport lemmas supporting Section 3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Potter Rate API and `\label{lem:potter-rewritten}` -/

/-- Set of admissible Potter constants $\varepsilon > 0$ at threshold $t$
(`lem:potter-rewritten`). -/
def potterSet (U : ℝ → ℝ) (α t : ℝ) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
    (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
      U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)}

lemma potterSet_def (U : ℝ → ℝ) (α t : ℝ) :
    potterSet U α t =
      {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
        (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
          U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)} := (rfl)

@[simp]
lemma mem_potterSet_iff {U : ℝ → ℝ} {α t ε : ℝ} :
    ε ∈ potterSet U α t ↔
      0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
        (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
          U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α) := by
  rw [potterSet_def]; rfl

lemma potterSet_mono {U : ℝ → ℝ} {α t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    potterSet U α t₁ ⊆ potterSet U α t₂ := fun _ hε ↦ by
  rw [mem_potterSet_iff] at hε ⊢
  exact ⟨hε.1, fun y hy x hxy ↦ hε.2 y (hle.trans hy) x hxy⟩

lemma potterRate_eq_sInf (U : ℝ → ℝ) (α t : ℝ) : potterRate U α t = sInf (potterSet U α t) := by
  rw [potterRate_def, potterSet_def]

lemma potterRate_nonneg (U : ℝ → ℝ) (α t : ℝ) : 0 ≤ potterRate U α t := by
  rw [potterRate_eq_sInf]
  exact Real.sInf_nonneg fun _ hε ↦ (mem_potterSet_iff.mp hε).1.le

lemma potterRate_antitone {U : ℝ → ℝ} {α t₁ t₂ : ℝ} (hne : (potterSet U α t₁).Nonempty)
    (hle : t₁ ≤ t₂) : potterRate U α t₂ ≤ potterRate U α t₁ := by
  rw [potterRate_eq_sInf, potterRate_eq_sInf]
  exact csInf_le_csInf ⟨0, fun _ hε ↦ (mem_potterSet_iff.mp hε).1.le⟩ hne (potterSet_mono hle)

lemma potterSet_tailRestrict_eq {U : ℝ → ℝ} {α t : ℝ} (ht : 1 < t) :
    potterSet (tailRestrict U) α t = potterSet U α t := by
  ext ε; simp only [mem_potterSet_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun y hy x hxy ↦ ?_
  have hy1 : 1 < y := ht.trans_le hy
  have hx1 : 1 < x := hy1.trans_le hxy
  rw [tailRestrict_def, tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h hx1).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hy1).elim)]

lemma potterRate_tailRestrict_eq {U : ℝ → ℝ} {α t : ℝ} (ht : 1 < t) :
    potterRate (tailRestrict U) α t = potterRate U α t := by
  rw [potterRate_eq_sInf, potterRate_eq_sInf, potterSet_tailRestrict_eq ht]

/-- Measurable version of `\label{lem:potter-rewritten}`: eventually nonempty `potterSet` and
`potterRate U α t → 0` as `t → ∞`. -/
lemma potterSet_nonempty_and_potterRate_tendsto_of_measurable {U : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hU : Asymptotics.IsRegularlyVarying U (1 / α)) (hmeas : Measurable U) :
    (∀ᶠ t in atTop, (potterSet U α t).Nonempty) ∧ Tendsto (potterRate U α) atTop (𝓝 0) := by
  let L : ℝ → ℝ := fun x ↦ x ^ (-(1 / α)) * U x
  have hL : Asymptotics.IsSlowlyVarying L :=
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hU
  have hL_meas : Measurable L := (measurable_id.pow_const _).mul hmeas
  have hex : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T > (0 : ℝ), ∀ t ≥ T, ε ∈ potterSet U α t := by
    intro ε hε0 hε1
    obtain ⟨T, hT0, hL_pos, hpot⟩ := hL.exists_potter_bound hL_meas (A := 1 + ε)
      (by linarith) (div_pos hε0 hα)
    refine ⟨T, hT0, fun t ht ↦ mem_potterSet_iff.mpr ⟨hε0, fun y hy x hxy ↦ ?_⟩⟩
    have hyT : T ≤ y := ht.trans hy; have hxT : T ≤ x := hyT.trans hxy
    have hy0 : 0 < y := hT0.trans_le hyT; have hx0 : 0 < x := hy0.trans_le hxy
    have hxy_pos : 0 < x / y := div_pos hx0 hy0
    have hyx_pos : 0 < y / x := div_pos hy0 hx0
    have hU_eq : U x / U y = (x / y) ^ (1 / α) * (L x / L y) := by
      have hp : ∀ {z : ℝ}, 0 < z → z ^ (1 / α) * z ^ (-(1 / α)) = 1 := fun {z} hz ↦ by
        rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
      rw [Real.div_rpow hx0.le hy0.le]; dsimp only [L]
      calc U x / U y = (x ^ (1 / α) * x ^ (-(1 / α)) * U x) /
            (y ^ (1 / α) * y ^ (-(1 / α)) * U y) := by rw [hp hx0, one_mul, hp hy0, one_mul]
        _ = (x ^ (1 / α) / y ^ (1 / α)) *
            ((x ^ (-(1 / α)) * U x) / (y ^ (-(1 / α)) * U y)) := by ring
    have h_up_L : L x / L y ≤ (1 + ε) * (x / y) ^ (ε / α) := by
      simpa [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy0).mpr hxy) (div_pos hε0 hα)] using
        hpot y hyT x hxT
    have h_dn_L : L y / L x ≤ (1 + ε) * (x / y) ^ (ε / α) := by
      have h1 := hpot x hxT y hyT
      rwa [Asymptotics.max_rpow_eq_of_le_one hyx_pos ((div_le_one hx0).mpr hxy) (div_pos hε0 hα),
        show y / x = (x / y)⁻¹ by simp, Real.inv_rpow hxy_pos.le,
        Real.rpow_neg hxy_pos.le, inv_inv] at h1
    have h_lo_L : (1 - ε) * (x / y) ^ (-(ε / α)) ≤ L x / L y := by
      have hinv := one_div_le_one_div_of_le (div_pos (hL_pos y hyT) (hL_pos x hxT)) h_dn_L
      rw [one_div_div, one_div, mul_inv, ← Real.rpow_neg hxy_pos.le] at hinv
      have h1m : 1 - ε ≤ (1 + ε)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]; nlinarith [sq_nonneg ε]
      exact (mul_le_mul_of_nonneg_right h1m (Real.rpow_nonneg hxy_pos.le _)).trans hinv
    constructor
    · rw [hU_eq]
      calc (1 - ε) * (x / y) ^ ((1 - ε) / α)
          = (x / y) ^ (1 / α) * ((1 - ε) * (x / y) ^ (-(ε / α))) := by
            rw [sub_div, Real.rpow_sub hxy_pos, Real.rpow_neg hxy_pos.le, div_eq_mul_inv]; ring
        _ ≤ (x / y) ^ (1 / α) * (L x / L y) :=
            mul_le_mul_of_nonneg_left h_lo_L (Real.rpow_nonneg hxy_pos.le _)
    · rw [hU_eq]
      calc (x / y) ^ (1 / α) * (L x / L y)
          ≤ (x / y) ^ (1 / α) * ((1 + ε) * (x / y) ^ (ε / α)) :=
            mul_le_mul_of_nonneg_left h_up_L (Real.rpow_nonneg hxy_pos.le _)
        _ = (1 + ε) * (x / y) ^ ((1 + ε) / α) := by rw [add_div, Real.rpow_add hxy_pos]; ring
  obtain ⟨T₀, _, hT₀⟩ := hex (1 / 2) (by norm_num) (by norm_num)
  refine ⟨eventually_atTop.mpr ⟨T₀, fun t ht ↦ ⟨1 / 2, hT₀ t ht⟩⟩, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, _, hT⟩ := hex (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨T, fun t ht ↦ ?_⟩
  have hle : potterRate U α t ≤ min (ε / 2) (1 / 2) := by
    rw [potterRate_eq_sInf]
    exact csInf_le ⟨0, fun _ he ↦ (mem_potterSet_iff.mp he).1.le⟩ (hT t ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (potterRate_nonneg U α t)]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Monotone version of `\label{lem:potter-rewritten}` via `tailRestrict U`, avoiding any global
measurability assumption on `U`. -/
lemma potterSet_nonempty_and_tendsto_potterRate {U : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hmono : MonotoneOn U (Set.Ioi 1)) (hU : Asymptotics.IsRegularlyVarying U (1 / α)) :
    (∀ᶠ t in atTop, (potterSet U α t).Nonempty) ∧ Tendsto (potterRate U α) atTop (𝓝 0) := by
  have hU_tr : Asymptotics.IsRegularlyVarying (tailRestrict U) (1 / α) :=
    hU.congr ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ by
      rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)])
  obtain ⟨hne_tr, hlim_tr⟩ :=
    potterSet_nonempty_and_potterRate_tendsto_of_measurable hα hU_tr (measurable_tailRestrict hmono)
  refine ⟨?_, hlim_tr.congr' ?_⟩
  · filter_upwards [hne_tr, eventually_gt_atTop (1 : ℝ)] with t ht h1
    rwa [← potterSet_tailRestrict_eq h1]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact potterRate_tailRestrict_eq ht

/-- Extracting the Potter inequalities at the infimum `ε := potterRate U α t`. -/
lemma potterRate_bounds {U : ℝ → ℝ} {α t y x : ℝ} (hne : (potterSet U α t).Nonempty)
    (hy0 : 0 < y) (hyt : t ≤ y) (hyx : y ≤ x) :
    (1 - potterRate U α t) * (x / y) ^ ((1 - potterRate U α t) / α) ≤ U x / U y ∧
      U x / U y ≤ (1 + potterRate U α t) * (x / y) ^ ((1 + potterRate U α t) / α) := by
  set ε₀ : ℝ := potterRate U α t
  have hbdd : BddBelow (potterSet U α t) := ⟨0, fun _ he ↦ (mem_potterSet_iff.mp he).1.le⟩
  have hseq : ∀ n : ℕ, ∃ ε ∈ potterSet U α t, ε < ε₀ + ((n : ℝ) + 1)⁻¹ := fun n ↦
    (csInf_lt_iff hbdd hne).mp (by
      rw [← potterRate_eq_sInf]; exact lt_add_of_pos_right ε₀ (inv_pos.mpr (by positivity)))
  choose ε hε_mem hε_lt using hseq
  have hε_lim : Tendsto ε atTop (𝓝 ε₀) := by
    have hup : Tendsto (fun n : ℕ ↦ ε₀ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 ε₀) := by
      simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := ε₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ by
        change potterRate U α t ≤ ε n
        rw [potterRate_eq_sInf]; exact csInf_le hbdd (hε_mem n))
      (fun n ↦ (hε_lt n).le)
  have hxy_pos : 0 < x / y := div_pos (hy0.trans_le hyx) hy0
  have hcont_lo : Continuous fun e : ℝ ↦ (1 - e) * (x / y) ^ ((1 - e) / α) :=
    (continuous_const.sub continuous_id).mul (continuous_const.rpow
      ((continuous_const.sub continuous_id).div_const α) fun _ ↦ Or.inl hxy_pos.ne')
  have hcont_hi : Continuous fun e : ℝ ↦ (1 + e) * (x / y) ^ ((1 + e) / α) :=
    (continuous_const.add continuous_id).mul (continuous_const.rpow
      ((continuous_const.add continuous_id).div_const α) fun _ ↦ Or.inl hxy_pos.ne')
  exact ⟨le_of_tendsto_of_tendsto (hcont_lo.continuousAt.tendsto.comp hε_lim) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ((mem_potterSet_iff.mp (hε_mem n)).2 y hyt x hyx).1),
    le_of_tendsto_of_tendsto tendsto_const_nhds (hcont_hi.continuousAt.tendsto.comp hε_lim)
      (Eventually.of_forall fun n ↦ ((mem_potterSet_iff.mp (hε_mem n)).2 y hyt x hyx).2)⟩

/-! ### 2. Hill-Spacing Bound (`\label{lem:hill-bound}`) -/

/-- Hill statistic expressed directly in terms of Rényi exponential order statistics. -/
def renyiHillStat (U : ℝ → ℝ) (n k : ℕ) (δ : Fin n → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
    Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k)))

lemma renyiHillStat_def (U : ℝ → ℝ) (n k : ℕ) :
    renyiHillStat U n k = fun δ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
      Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k))) :=
  (rfl)

@[simp]
lemma renyiHillStat_apply (U : ℝ → ℝ) (n k : ℕ) (δ : Fin n → ℝ) :
    renyiHillStat U n k δ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
      Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k))) :=
  (rfl)

lemma measurable_renyiHillStat {U : ℝ → ℝ} (hU : Measurable U) (n k : ℕ) :
    Measurable (renyiHillStat U n k) := by
  rw [renyiHillStat_def]
  exact measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 k) fun i _ ↦
    Real.measurable_log.comp ((hU.comp (Real.measurable_exp.comp
      (measurable_renyiOrderDec n i))).div
      (hU.comp (Real.measurable_exp.comp (measurable_renyiOrderDec n k)))))

/-- `\label{lem:hill-bound}`: deterministic sandwich for `α * renyiHillStat U n k δ` on
`{b ≤ renyiOrderDec n δ k}` in terms of `ε := potterRate U α (exp b)` and `∑_{j < k - 1} δ j`. -/
theorem lem_hill_bound {U : ℝ → ℝ} {α b : ℝ} {n k : ℕ} {δ : Fin n → ℝ} (hα : 0 < α) (hk : 1 ≤ k)
    (hb : 0 < b) (hUpos : ∀ t > (1 : ℝ), 0 < U t)
    (hne : (potterSet U α (Real.exp b)).Nonempty) (hε1 : potterRate U α (Real.exp b) < 1)
    (hδ_nn : ∀ j : Fin n, 0 ≤ δ j) (hEk : b ≤ renyiOrderDec n δ k) :
    let ε := potterRate U α (Real.exp b)
    let S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j
    α * Real.log (1 - ε) + (1 - ε) * (S / (k : ℝ)) ≤ α * renyiHillStat U n k δ ∧
      α * renyiHillStat U n k δ ≤ α * Real.log (1 + ε) + (1 + ε) * (S / (k : ℝ)) := by
  intro ε S
  have hε_nn : 0 ≤ ε := potterRate_nonneg U α (Real.exp b)
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pε : 0 < 1 + ε := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      α * Real.log (1 - ε) + (1 - ε) * (renyiOrderDec n δ i - renyiOrderDec n δ k) ≤
        α * Real.log (U (Real.exp (renyiOrderDec n δ i)) /
          U (Real.exp (renyiOrderDec n δ k))) ∧
      α * Real.log (U (Real.exp (renyiOrderDec n δ i)) /
          U (Real.exp (renyiOrderDec n δ k))) ≤
        α * Real.log (1 + ε) + (1 + ε) * (renyiOrderDec n δ i - renyiOrderDec n δ k) := by
    intro i hi
    have hE_le : renyiOrderDec n δ k ≤ renyiOrderDec n δ i :=
      renyiOrderDec_antitone hδ_nn (Finset.mem_Icc.mp hi).2
    let y : ℝ := Real.exp (renyiOrderDec n δ k); let x : ℝ := Real.exp (renyiOrderDec n δ i)
    have hy_pos : 0 < y := Real.exp_pos _
    have hy_ge : Real.exp b ≤ y := Real.exp_le_exp.mpr hEk
    have hxy : y ≤ x := Real.exp_le_exp.mpr hE_le
    have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr hb).trans_le hy_ge
    obtain ⟨hpot_lo, hpot_hi⟩ := potterRate_bounds hne hy_pos hy_ge hxy
    have hxy_exp : x / y = Real.exp (renyiOrderDec n δ i - renyiOrderDec n δ k) := by
      dsimp only [x, y]; rw [← Real.exp_sub]
    have hlog_lo := Real.log_le_log (mul_pos h1mε (Real.rpow_pos_of_pos
      (div_pos (hy_pos.trans_le hxy) hy_pos) _)) hpot_lo
    have hlog_hi := Real.log_le_log (div_pos (hUpos x (hy1.trans_le hxy)) (hUpos y hy1)) hpot_hi
    rw [show (1 - ε) * (x / y) ^ ((1 - ε) / α) =
        (1 - ε) * Real.exp ((1 - ε) / α * (renyiOrderDec n δ i - renyiOrderDec n δ k)) by
        rw [hxy_exp, ← Real.exp_mul, mul_comm _ ((1 - ε) / α)],
      Real.log_mul h1mε.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_lo
    rw [show (1 + ε) * (x / y) ^ ((1 + ε) / α) =
        (1 + ε) * Real.exp ((1 + ε) / α * (renyiOrderDec n δ i - renyiOrderDec n δ k)) by
        rw [hxy_exp, ← Real.exp_mul, mul_comm _ ((1 + ε) / α)],
      Real.log_mul h1pε.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_hi
    have hm_lo := mul_le_mul_of_nonneg_left hlog_lo hα.le
    have hm_hi := mul_le_mul_of_nonneg_left hlog_hi hα.le
    rw [show α * (Real.log (1 - ε) + (1 - ε) / α * (renyiOrderDec n δ i - renyiOrderDec n δ k)) =
      α * Real.log (1 - ε) + (1 - ε) * (renyiOrderDec n δ i - renyiOrderDec n δ k) by
      field_simp [hα.ne']] at hm_lo
    rw [show α * (Real.log (1 + ε) + (1 + ε) / α * (renyiOrderDec n δ i - renyiOrderDec n δ k)) =
      α * Real.log (1 + ε) + (1 + ε) * (renyiOrderDec n δ i - renyiOrderDec n δ k) by
      field_simp [hα.ne']] at hm_hi
    exact ⟨hm_lo, hm_hi⟩
  have hsum_diff : ∑ i ∈ Finset.Icc 1 k, (renyiOrderDec n δ i - renyiOrderDec n δ k) = S := by
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), sub_self, zero_add]
    exact sum_renyiOrderDec_sub_eq n k δ
  have hcard : ((Finset.Icc 1 k).card : ℝ) = k := by
    rw [Nat.card_Icc]; exact congrArg Nat.cast (by omega)
  have hsum_lo := Finset.sum_le_sum fun i hi ↦ (hterm i hi).1
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum_diff] at hsum_lo
  have hsum_hi := Finset.sum_le_sum fun i hi ↦ (hterm i hi).2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum_diff] at hsum_hi
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hk_pos.le)
  have hmul_hi := mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hk_pos.le)
  have hL : (k : ℝ)⁻¹ * ((k : ℝ) * (α * Real.log (1 - ε)) + (1 - ε) * S) =
      α * Real.log (1 - ε) + (1 - ε) * (S / (k : ℝ)) := by field_simp [hk_pos.ne']
  have hR : (k : ℝ)⁻¹ * ((k : ℝ) * (α * Real.log (1 + ε)) + (1 + ε) * S) =
      α * Real.log (1 + ε) + (1 + ε) * (S / (k : ℝ)) := by field_simp [hk_pos.ne']
  have hM : (k : ℝ)⁻¹ * (α * ∑ i ∈ Finset.Icc 1 k,
      Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k)))) =
      α * renyiHillStat U n k δ := by rw [renyiHillStat_apply]; ring
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Filter-Parameterized Gamma Moderate Deviations and Bounded-`θ` Lower Bounds -/

private lemma gammaMeasure_real_pos_of_Ioo {m : ℕ} (hm : 1 ≤ m) {L U : ℝ} {s : Set ℝ}
    (hL : 0 < L) (hLU : L < U) (hs : Set.Ioo L U ⊆ s) :
    0 < (gammaMeasure (m : ℝ) 1).real s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let c : ℝ := 1 ^ (m : ℝ) / Real.Gamma (m : ℝ) * L ^ ((m : ℝ) - 1) * Real.exp (-U)
  have hc_pos : 0 < c := by have := Real.Gamma_pos_of_pos hm_pos; positivity
  have hpdf : ∀ x ∈ Set.Ioo L U, ENNReal.ofReal c ≤ gammaPDF (m : ℝ) 1 x := fun x hx ↦ by
    have hx0 : 0 < x := hL.trans hx.1
    rw [gammaPDF_of_nonneg hx0.le]; refine ENNReal.ofReal_le_ofReal ?_
    have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
    have hrp : L ^ ((m : ℝ) - 1) ≤ x ^ ((m : ℝ) - 1) := Real.rpow_le_rpow hL.le hx.1.le hm1
    have hexp : Real.exp (-U) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
    have hgam : 0 < 1 ^ (m : ℝ) / Real.Gamma (m : ℝ) := by
      have := Real.Gamma_pos_of_pos hm_pos; positivity
    rw [one_mul]; dsimp only [c]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrp hgam.le) hexp (Real.exp_pos _).le
      (mul_nonneg hgam.le (Real.rpow_nonneg hx0.le _))
  have hmeas : ENNReal.ofReal c * ENNReal.ofReal (U - L) ≤
      gammaMeasure (m : ℝ) 1 (Set.Ioo L U) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ioo, ← Real.volume_Ioo,
      ← setLIntegral_const (Set.Ioo L U) (ENNReal.ofReal c)]
    exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpdf)
  have hpos_enn : 0 < gammaMeasure (m : ℝ) 1 (Set.Ioo L U) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hLU)).ne') hmeas
  exact (ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)).trans_le (measureReal_mono hs)

private lemma gammaMeasure_real_lower_of_tilted_interval {a β c : ℝ} {s : Set ℝ} (ha : 0 < a)
    (hβ : 0 < β) (hc : 0 < c) (hL : 0 < a * β - c)
    (hs : Set.Ioo (a * β - c) (a * β + c) ⊆ s) :
    β ^ a * Real.exp (min ((β⁻¹ - 1) * (a * β - c)) ((β⁻¹ - 1) * (a * β + c))) *
        (1 - a * β ^ 2 / c ^ 2) ≤ (gammaMeasure a 1).real s := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  let _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  let _ : IsProbabilityMeasure (gammaMeasure a β⁻¹) := isProbabilityMeasure_gammaMeasure ha hr
  let L : ℝ := a * β - c; let U : ℝ := a * β + c
  let M : ℝ := min ((β⁻¹ - 1) * L) ((β⁻¹ - 1) * U)
  have hpdf_ratio : ∀ x ∈ Set.Ioo L U,
      ENNReal.ofReal (β ^ a * Real.exp M) * gammaPDF a β⁻¹ x ≤ gammaPDF a 1 x := fun x hx ↦ by
    have hx0 : 0 < x := hL.trans hx.1
    rw [gammaPDF_of_nonneg hx0.le, gammaPDF_of_nonneg hx0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM_le : M ≤ (β⁻¹ - 1) * x := by
      rcases le_total 0 (β⁻¹ - 1) with h1 | h1
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1.le h1)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2.le h1)
    have hβa : β ^ a ≠ 0 := (Real.rpow_pos_of_pos hβ a).ne'
    have heq_id : β ^ a * Real.exp ((β⁻¹ - 1) * x) *
          ((β⁻¹) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x))) =
        1 ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) := by
      rw [Real.inv_rpow hβ.le, one_rpow, one_mul]
      calc β ^ a * Real.exp ((β⁻¹ - 1) * x) *
            ((β ^ a)⁻¹ / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x)))
          = (β ^ a * (β ^ a)⁻¹) / Real.Gamma a * x ^ (a - 1) *
              (Real.exp (-(β⁻¹ * x)) * Real.exp ((β⁻¹ - 1) * x)) := by ring
        _ = 1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-x) := by
          rw [mul_inv_cancel₀ hβa, ← Real.exp_add, show -(β⁻¹ * x) + (β⁻¹ - 1) * x = -x by ring]
    rw [← heq_id]
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hcoef : 0 ≤ (β⁻¹) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x)) := by
      positivity
    gcongr
  have hmeas_Ioo : ENNReal.ofReal (β ^ a * Real.exp M) * gammaMeasure a β⁻¹ (Set.Ioo L U) ≤
      gammaMeasure a 1 (Set.Ioo L U) := by
    have hm_pdf : Measurable (gammaPDF a β⁻¹) := (measurable_gammaPDFReal a β⁻¹).ennreal_ofReal
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioo,
      withDensity_apply _ measurableSet_Ioo, ← lintegral_const_mul _ hm_pdf]
    exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpdf_ratio)
  have hcheb : 1 - a * β ^ 2 / c ^ 2 ≤ (gammaMeasure a β⁻¹).real (Set.Ioo L U) := by
    have hcompl : {x : ℝ | c ≤ |x - a * β|}ᶜ = Set.Ioo L U := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_Ioo, abs_sub_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hbd := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure ha hr) hc
    simp only [id_eq, integral_id_gammaMeasure ha hr, variance_id_gammaMeasure ha hr,
      div_inv_eq_mul, inv_pow] at hbd
    have hbd_real : (gammaMeasure a β⁻¹).real {x : ℝ | c ≤ |x - a * β|} ≤ a * β ^ 2 / c ^ 2 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd
    have hm_set : MeasurableSet {x : ℝ | c ≤ |x - a * β|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
    rw [← hcompl, measureReal_compl hm_set, probReal_univ]; linarith
  have hreal_Ioo := ENNReal.toReal_mono (measure_ne_top (gammaMeasure a 1) _) hmeas_Ioo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    ← measureReal_def] at hreal_Ioo
  exact (mul_le_mul_of_nonneg_left hcheb (by positivity)).trans
    (hreal_Ioo.trans (measureReal_mono hs))

private lemma inv_mul_log_gammaMeasure_signed_lower {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ}
    (hm : 1 ≤ m) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) (hlt : s * (θ + 2 * δ) < 1)
    (hcheb : (1 - s * (θ + δ)) ^ 2 / ((m : ℝ) * δ ^ 2) ≤ 1 / 2) {S : Set ℝ}
    (hS : Set.Ioo ((m : ℝ) * (1 - s * (θ + δ)) - (m : ℝ) * δ)
      ((m : ℝ) * (1 - s * (θ + δ)) + (m : ℝ) * δ) ⊆ S) :
    -rateFun (s * (θ + δ)) - (θ + δ) * δ / (1 - s * (θ + δ)) + (m : ℝ)⁻¹ * Real.log (1 / 2) ≤
      (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real S) ∧
      0 < (gammaMeasure (m : ℝ) 1).real S := by
  let β : ℝ := 1 - s * (θ + δ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ_pos : 0 < β := by rcases hs with rfl | rfl <;> dsimp only [β] <;> linarith
  have hL : 0 < β - δ := by rcases hs with rfl | rfl <;> dsimp only [β] <;> linarith
  have hraw := gammaMeasure_real_lower_of_tilted_interval hm_pos hβ_pos (mul_pos hm_pos hδ)
    (by rw [← mul_sub]; exact mul_pos hm_pos hL) hS
  have hmin_eq : min ((β⁻¹ - 1) * ((m : ℝ) * β - (m : ℝ) * δ))
      ((β⁻¹ - 1) * ((m : ℝ) * β + (m : ℝ) * δ)) =
      (m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) := by
    rw [show (β⁻¹ - 1) * ((m : ℝ) * β - (m : ℝ) * δ) = (m : ℝ) * ((β⁻¹ - 1) * (β - δ)) by ring,
      show (β⁻¹ - 1) * ((m : ℝ) * β + (m : ℝ) * δ) = (m : ℝ) * ((β⁻¹ - 1) * (β + δ)) by ring,
      ← mul_min_of_nonneg _ _ hm_pos.le]
  rw [hmin_eq, show (m : ℝ) * β ^ 2 / ((m : ℝ) * δ) ^ 2 = β ^ 2 / ((m : ℝ) * δ ^ 2) by
    field_simp [hm_pos.ne']] at hraw
  have hlow : β ^ (m : ℝ) *
      Real.exp ((m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ))) * (1 / 2) ≤
      (gammaMeasure (m : ℝ) 1).real S :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hraw
  have hp_pos : 0 < (gammaMeasure (m : ℝ) 1).real S := lt_of_lt_of_le (by positivity) hlow
  have hlog := Real.log_le_log (by positivity) hlow
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow hβ_pos, Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm_pos.le)
  have hmin_id : Real.log β + min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) =
      -rateFun (s * (θ + δ)) - (θ + δ) * δ / β := by
    rw [rateFun_def, show 1 - s * (θ + δ) = β from rfl]
    rcases hs with rfl | rfl
    · have hβ1 : β < 1 := by dsimp only [β]; linarith
      rw [min_eq_left (mul_le_mul_of_nonneg_left (by linarith)
        (sub_pos.mpr ((one_lt_inv₀ hβ_pos).mpr hβ1)).le),
        show 1 * (θ + δ) = 1 - β by dsimp only [β]; linarith]
      field_simp [hβ_pos.ne']; ring
    · have h1β : 1 < β := by dsimp only [β]; linarith
      rw [min_eq_right (mul_le_mul_of_nonpos_left (by linarith)
        (sub_neg.mpr (inv_lt_one_of_one_lt₀ h1β)).le),
        show -1 * (θ + δ) = -(β - 1) by dsimp only [β]; linarith,
        show θ + δ = β - 1 by dsimp only [β]; linarith]
      field_simp [hβ_pos.ne']; ring
  have hid : (m : ℝ)⁻¹ * ((m : ℝ) * Real.log β +
      (m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) + Real.log (1 / 2)) =
      -rateFun (s * (θ + δ)) - (θ + δ) * δ / β + (m : ℝ)⁻¹ * Real.log (1 / 2) := by
    rw [← hmin_id]; field_simp [hm_pos.ne']
  exact ⟨by linarith, hp_pos⟩

private lemma gammaMeasure_real_eq_of_subset_singleton {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {s t : Set ℝ} {c : ℝ} (hst : s ⊆ t) (hts : t ⊆ ({c} : Set ℝ) ∪ s) :
    (gammaMeasure a r).real s = (gammaMeasure a r).real t := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h0 : (gammaMeasure a r).real {c} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  linarith [measureReal_mono (μ := gammaMeasure a r) hst,
    measureReal_mono (μ := gammaMeasure a r) hts,
    measureReal_union_le (μ := gammaMeasure a r) {c} s]

private lemma tendsto_inv_mul_sq_log_gammaMeasure_signed_along {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} {θ p : ι → ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i) (hθ_zero : Tendsto θ l (𝓝 0))
    (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop)
    (hup_p : ∀ᶠ i in l, 1 ≤ m i → 0 < p i → p i ≤ Real.exp (-(m i : ℝ) * rateFun (s * θ i)))
    (hlow_p : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ᶠ i in l,
      (1 - s * (1 + δ) * θ i) ^ 2 / ((m i : ℝ) * (δ * θ i) ^ 2) ≤ 1 / 2 →
      -rateFun (s * ((1 + δ) * θ i)) - ((1 + δ) * θ i) * (δ * θ i) / (1 - s * (1 + δ) * θ i) +
          (m i : ℝ)⁻¹ * Real.log (1 / 2) ≤ (m i : ℝ)⁻¹ * Real.log (p i) ∧ 0 < p i) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (p i)) l (𝓝 (-(1 / 2 : ℝ))) := by
  let L : ℝ → ι → ℝ := fun δ i ↦
    -(rateFun (s * ((1 + δ) * θ i)) / (((1 + δ) * θ i) ^ 2 / 2)) * ((1 + δ) ^ 2 / 2) -
      (1 + δ) * δ / (1 - s * (1 + δ) * θ i)
  have hlim_sq : Tendsto (fun x : ℝ ↦ rateFun (s * x) / (x ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
    rcases hs with rfl | rfl
    · simpa using tendsto_rateFun_div_sq
    · simpa using tendsto_rateFun_neg_div_sq
  have hU_lim : Tendsto (fun i ↦ -rateFun (s * θ i) / (θ i) ^ 2) l (𝓝 (-(1 / 2 : ℝ))) := by
    rw [show (fun i ↦ -rateFun (s * θ i) / (θ i) ^ 2) =
      fun i ↦ -(1 / 2 : ℝ) * (rateFun (s * θ i) / (θ i ^ 2 / 2)) by funext i; ring]
    simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
      (hlim_sq.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
        (hθ_pos.mono fun _ hi ↦ Set.mem_compl_singleton_iff.mpr hi.ne')))
  have hL_lim : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      Tendsto (L δ) l (𝓝 (-((1 + δ) ^ 2 / 2 + (1 + δ) * δ))) := fun δ hδ0 _ ↦ by
    have hu_map : Tendsto (fun i ↦ (1 + δ) * θ i) l (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := 1 + δ)).mul hθ_zero)
        (hθ_pos.mono fun _ hi ↦ Set.mem_compl_singleton_iff.mpr (mul_ne_zero (by linarith) hi.ne'))
    have h1 := ((hlim_sq.comp hu_map).neg).mul (tendsto_const_nhds (x := (1 + δ) ^ 2 / 2))
    have hβ_lim : Tendsto (fun i ↦ 1 - s * (1 + δ) * θ i) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := s * (1 + δ))).mul hθ_zero)
    rw [show -((1 + δ) ^ 2 / 2 + (1 + δ) * δ) = -(1 : ℝ) * ((1 + δ) ^ 2 / 2) -
      (1 + δ) * δ / 1 by ring]
    exact h1.sub ((tendsto_const_nhds (x := (1 + δ) * δ)).div hβ_lim one_ne_zero)
  have hcheb_ev : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ i in l,
      (1 - s * (1 + δ) * θ i) ^ 2 / ((m i : ℝ) * (δ * θ i) ^ 2) ≤ 1 / 2 := fun {δ} hδ0 ↦ by
    have hβ_lim : Tendsto (fun i ↦ 1 - s * (1 + δ) * θ i) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := s * (1 + δ))).mul hθ_zero)
    filter_upwards [hm.eventually (eventually_ge_atTop 1), hθ_pos,
      ((hβ_lim.pow 2).div_atTop (hmθ.const_mul_atTop (sq_pos_of_pos hδ0))).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hm1 hθi hcb
    rwa [show (1 - s * (1 + δ) * θ i) ^ 2 / ((m i : ℝ) * (δ * θ i) ^ 2) =
        (1 - s * (1 + δ) * θ i) ^ 2 / (δ ^ 2 * ((m i : ℝ) * (θ i) ^ 2)) by
      field_simp [(Nat.cast_pos.mpr hm1).ne', hδ0.ne', hθi.ne']]
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun d : ℝ ↦ (1 + d) ^ 2 / 2 + (1 + d) * d) 0) (ε / 2)
    (half_pos hε)
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
  have hδ_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_quad : (1 + δ) ^ 2 / 2 + (1 + δ) * δ < 1 / 2 + ε / 2 := by
    have hdist := hr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr0))
    rw [show (1 + (0 : ℝ)) ^ 2 / 2 + (1 + 0) * 0 = 1 / 2 by norm_num,
      Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  have hlog2_lim : Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (1 / 2)) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hmθ).mul_const (Real.log (1 / 2))
  filter_upwards [hm.eventually (eventually_ge_atTop 1), hθ_pos,
    hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hup_p, hlow_p (1 / 4) (by norm_num) (by norm_num), hlow_p δ hδ0 hδ_half,
    hcheb_ev (by norm_num : (0 : ℝ) < 1 / 4), hcheb_ev hδ0,
    hU_lim.eventually (Iio_mem_nhds (show -(1 / 2 : ℝ) < -(1 / 2 : ℝ) + ε by linarith)),
    (hL_lim δ hδ0 hδ_half).eventually
      (Ioi_mem_nhds (show -(1 / 2 : ℝ) - ε / 2 < -((1 + δ) ^ 2 / 2 + (1 + δ) * δ) by linarith)),
    hlog2_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with
    i hm1 hθi _ hupi hlowq hlowδ hcbq hcbδ hU1 hL2 hlog2
  have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr hm1
  have hp_pos : 0 < p i := (hlowq hcbq).2
  have hlog_up : ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (p i) ≤ -rateFun (s * θ i) / (θ i) ^ 2 := by
    have hlog := Real.log_le_log hp_pos (hupi hm1 hp_pos); rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (inv_nonneg.mpr (mul_pos hm_pos (sq_pos_of_pos hθi)).le)
    rwa [show ((m i : ℝ) * (θ i) ^ 2)⁻¹ * (-(m i : ℝ) * rateFun (s * θ i)) =
      -rateFun (s * θ i) / (θ i) ^ 2 by field_simp [hm_pos.ne', hθi.ne']] at hmul
  have h1u : 1 - s * (1 + δ) * θ i ≠ 0 := by rcases hs with rfl | rfl <;> nlinarith
  have hlog_low : L δ i + ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (1 / 2) ≤
      ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (p i) := by
    have hmul := mul_le_mul_of_nonneg_left (hlowδ hcbδ).1 (inv_nonneg.mpr (sq_nonneg (θ i)))
    have hidL : (θ i ^ 2)⁻¹ * (-rateFun (s * ((1 + δ) * θ i)) -
        ((1 + δ) * θ i) * (δ * θ i) / (1 - s * (1 + δ) * θ i) + (m i : ℝ)⁻¹ * Real.log (1 / 2)) =
        L δ i + ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (1 / 2) := by
      dsimp only [L]; field_simp [hm_pos.ne', hθi.ne', h1u, show (1 + δ : ℝ) ≠ 0 by linarith]
    have hidR : (θ i ^ 2)⁻¹ * ((m i : ℝ)⁻¹ * Real.log (p i)) =
        ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (p i) := by field_simp [hm_pos.ne', hθi.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt] at hlog2; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_inv_mul_sq_log_gammaMeasure_along_ge {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_zero : Tendsto θ l (𝓝 0)) (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | (m i : ℝ) * (1 + θ i) ≤ x}))
      l (𝓝 (-(1 / 2 : ℝ))) := by
  refine tendsto_inv_mul_sq_log_gammaMeasure_signed_along (-1) (Or.inr rfl) hm hθ_pos hθ_zero
    hmθ (hθ_pos.mono fun _ hθi hm1 _ ↦ by simpa using gammaMeasure_real_ge_le hm1 hθi.le) ?_
  intro δ hδ0 _
  filter_upwards [hm.eventually (eventually_ge_atTop 1), hθ_pos] with i hm1 hθi hcb
  have h1 := inv_mul_log_gammaMeasure_signed_lower (Or.inr rfl) hm1 hθi.le (mul_pos hδ0 hθi)
    (by have := mul_pos hδ0 hθi; linarith)
    (by rwa [show 1 - -1 * (θ i + δ * θ i) = 1 - -1 * (1 + δ) * θ i by ring])
    (S := {x | (m i : ℝ) * (1 + θ i) ≤ x})
    (fun x hx ↦ by
      change (m i : ℝ) * (1 + θ i) ≤ x
      have hEq : (m i : ℝ) * (1 + θ i) =
          (m i : ℝ) * (1 - -1 * (θ i + δ * θ i)) - (m i : ℝ) * (δ * θ i) := by ring
      linarith [hx.1])
  rwa [show θ i + δ * θ i = (1 + δ) * θ i by ring,
    show 1 - -1 * ((1 + δ) * θ i) = 1 - -1 * (1 + δ) * θ i by ring] at h1

lemma tendsto_inv_mul_sq_log_gammaMeasure_along_gt {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_zero : Tendsto θ l (𝓝 0)) (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | (m i : ℝ) * (1 + θ i) < x}))
      l (𝓝 (-(1 / 2 : ℝ))) :=
  (tendsto_inv_mul_sq_log_gammaMeasure_along_ge hm hθ_pos hθ_zero hmθ).congr'
    ((hm.eventually (eventually_ge_atTop 1)).mono fun i hm1 ↦ by
      dsimp only
      rw [← gammaMeasure_real_eq_of_subset_singleton (Nat.cast_pos.mpr hm1) one_pos
        (s := {x | (m i : ℝ) * (1 + θ i) < x}) (t := {x | (m i : ℝ) * (1 + θ i) ≤ x})
        (c := (m i : ℝ) * (1 + θ i))
        (fun _ hx ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hx)))
        (fun _ hx ↦ (Set.mem_ofPred.mp hx).eq_or_lt.elim (fun h ↦ Or.inl h.symm) Or.inr)])

lemma tendsto_inv_mul_sq_log_gammaMeasure_along_le {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_zero : Tendsto θ l (𝓝 0)) (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | x ≤ (m i : ℝ) * (1 - θ i)}))
      l (𝓝 (-(1 / 2 : ℝ))) := by
  refine tendsto_inv_mul_sq_log_gammaMeasure_signed_along 1 (Or.inl rfl) hm hθ_pos hθ_zero hmθ
    ?_ ?_
  · filter_upwards [hθ_pos, hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      i hθi hθ_half hm1 _
    simpa using gammaMeasure_real_le_le hm1 hθi.le (by linarith)
  · intro δ hδ0 hδ_half
    filter_upwards [hm.eventually (eventually_ge_atTop 1), hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hm1 hθi hθ_half hcb
    have h1 := inv_mul_log_gammaMeasure_signed_lower (Or.inl rfl) hm1 hθi.le (mul_pos hδ0 hθi)
      (by nlinarith) (by rwa [show 1 - 1 * (θ i + δ * θ i) = 1 - 1 * (1 + δ) * θ i by ring])
      (S := {x | x ≤ (m i : ℝ) * (1 - θ i)})
      (fun x hx ↦ by
        change x ≤ (m i : ℝ) * (1 - θ i)
        have hEq : (m i : ℝ) * (1 - θ i) =
            (m i : ℝ) * (1 - 1 * (θ i + δ * θ i)) + (m i : ℝ) * (δ * θ i) := by ring
        linarith [hx.2])
    rw [show θ i + δ * θ i = (1 + δ) * θ i by ring,
      show 1 - 1 * ((1 + δ) * θ i) = 1 - (1 + δ) * θ i by ring] at h1
    simpa only [one_mul] using h1

lemma tendsto_inv_mul_sq_log_gammaMeasure_along_lt {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_zero : Tendsto θ l (𝓝 0)) (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | x < (m i : ℝ) * (1 - θ i)}))
      l (𝓝 (-(1 / 2 : ℝ))) :=
  (tendsto_inv_mul_sq_log_gammaMeasure_along_le hm hθ_pos hθ_zero hmθ).congr'
    ((hm.eventually (eventually_ge_atTop 1)).mono fun i hm1 ↦ by
      dsimp only
      rw [← gammaMeasure_real_eq_of_subset_singleton (Nat.cast_pos.mpr hm1) one_pos
        (s := {x | x < (m i : ℝ) * (1 - θ i)}) (t := {x | x ≤ (m i : ℝ) * (1 - θ i)})
        (c := (m i : ℝ) * (1 - θ i))
        (fun _ hx ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hx)))
        (fun _ hx ↦ (Set.mem_ofPred.mp hx).eq_or_lt.elim Or.inl Or.inr)])

lemma tendsto_inv_mul_sq_log_gammaMeasure_along {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_zero : Tendsto θ l (𝓝 0)) (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | (m i : ℝ) * (1 + θ i) < x}))
        l (𝓝 (-(1 / 2 : ℝ))) ∧
      Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ *
          Real.log ((gammaMeasure (m i : ℝ) 1).real {x | x < (m i : ℝ) * (1 - θ i)}))
        l (𝓝 (-(1 / 2 : ℝ))) :=
  ⟨tendsto_inv_mul_sq_log_gammaMeasure_along_gt hm hθ_pos hθ_zero hmθ,
   tendsto_inv_mul_sq_log_gammaMeasure_along_lt hm hθ_pos hθ_zero hmθ⟩

private lemma eventually_of_clusterPt_Icc {ι : Type*} {l : Filter ι} {θ : ι → ℝ} {C : ℝ}
    (hθ_mem : ∀ᶠ i in l, θ i ∈ Set.Icc (0 : ℝ) C) {P : ι → Prop}
    (hcluster : ∀ θs ∈ Set.Icc (0 : ℝ) C, ∀ l' : Filter ι, l'.NeBot → l' ≤ l →
      Tendsto θ l' (𝓝 θs) → ¬ (∀ᶠ i in l', ¬ P i)) :
    ∀ᶠ i in l, P i := by
  by_contra hnot
  let lB : Filter ι := l ⊓ 𝓟 {i | ¬ P i}
  have hlB : lB.NeBot := Filter.frequently_iff_neBot.mp (Filter.not_eventually.mp hnot)
  have hlB_le : lB ≤ l := inf_le_left
  obtain ⟨θs, hθs_mem, hcp⟩ := isCompact_Icc.exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (hlB_le hθ_mem)))
  let l' : Filter ι := lB ⊓ Filter.comap θ (𝓝 θs)
  have hl' : l'.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.inf_eq_bot_iff.mp hbot
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    exact hcp.ne (Filter.inf_eq_bot_iff.mpr ⟨W, hW, θ '' U, Filter.image_mem_map hU,
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun _ hxW ⟨y, hyU, hy⟩ ↦
        Set.notMem_empty y (hUV ▸ ⟨hyU, hWV (by simpa [hy] using hxW)⟩))⟩)
  exact hcluster θs hθs_mem l' hl' (inf_le_left.trans hlB_le)
    (tendsto_comap.mono_left inf_le_right)
    (Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self _)))

private lemma eventually_antitone_prob_ge_exp_rateFun {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} {C s : ℝ} (hs : s = 1 ∨ s = -1) (hsC : s * C < 1) (hm : Tendsto m l atTop)
    (hθ_pos : ∀ᶠ i in l, 0 < θ i) (hC : ∀ᶠ i in l, θ i ≤ C) (p : ℕ → ℝ → ℝ)
    (hp_pos : ∀ m₀ : ℕ, 1 ≤ m₀ → ∀ t : ℝ, s * t < 1 → 0 < p m₀ t)
    (hp_anti : ∀ m₀ : ℕ, 1 ≤ m₀ → ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → p m₀ t₂ ≤ p m₀ t₁)
    (hp_md : ∀ l' : Filter ι, l'.NeBot → l' ≤ l → Tendsto θ l' (𝓝 0) →
      Tendsto (fun i ↦ ((m i : ℝ) * (θ i) ^ 2)⁻¹ * Real.log (p (m i) (θ i))) l'
        (𝓝 (-(1 / 2 : ℝ))))
    (hp_ld : ∀ t : ℝ, 0 < t → s * t < 1 →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (p n t)) atTop (𝓝 (-rateFun (s * t)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (s * θ i))) ≤ p (m i) (θ i) := fun ε hε ↦ by
  refine eventually_of_clusterPt_Icc
    (by filter_upwards [hθ_pos, hC] with i hi1 hi2; exact ⟨hi1.le, hi2⟩)
    fun θs hθs l' hl' hl'_le hθ_lim hbad ↦ ?_
  have hsθs1 : s * θs < 1 := by rcases hs with rfl | rfl <;> linarith [hθs.1, hθs.2]
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rcases hθs.1.eq_or_lt with rfl | hθs_pos
  · have hlim_sq : Tendsto (fun x : ℝ ↦ rateFun (s * x) / (x ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
      rcases hs with rfl | rfl
      · simpa using tendsto_rateFun_div_sq
      · simpa using tendsto_rateFun_neg_div_sq
    have hrf : Tendsto (fun i ↦ rateFun (s * θ i) / ((θ i) ^ 2 / 2)) l' (𝓝 1) :=
      hlim_sq.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim
        ((hθ_pos.filter_mono hl'_le).mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'))
    have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hp_md l' hl' hl'_le hθ_lim).div hrf one_ne_zero)
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) / 1) = -1 by norm_num] at hmul
    have hcongr : Tendsto (fun i ↦ ((m i : ℝ) * rateFun (s * θ i))⁻¹ * Real.log (p (m i) (θ i)))
        l' (𝓝 (-1)) := by
      refine hmul.congr' ?_
      filter_upwards [hθ_pos.filter_mono hl'_le, hC.filter_mono hl'_le,
        (hm.mono_left hl'_le).eventually (eventually_ge_atTop 1)] with i hθi hiC hm1
      have hsi : s * θ i < 1 := by rcases hs with rfl | rfl <;> linarith
      have hrf_pos : 0 < rateFun (s * θ i) :=
        rateFun_pos_of_ne_zero hsi (mul_ne_zero hs_ne hθi.ne')
      dsimp only [Function.comp_apply, Pi.div_apply]
      field_simp [(Nat.cast_pos.mpr hm1).ne', hθi.ne', hrf_pos.ne']
    have hev : ∀ᶠ i in l',
        Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (s * θ i))) ≤ p (m i) (θ i) := by
      filter_upwards [hcongr.eventually (Ici_mem_nhds (show -(1 + ε) < -1 by linarith)),
        hθ_pos.filter_mono hl'_le, hC.filter_mono hl'_le,
        (hm.mono_left hl'_le).eventually (eventually_ge_atTop 1)] with i hi hθi hiC hm1
      have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr hm1
      have hsi : s * θ i < 1 := by rcases hs with rfl | rfl <;> linarith
      have hrf_pos : 0 < rateFun (s * θ i) :=
        rateFun_pos_of_ne_zero hsi (mul_ne_zero hs_ne hθi.ne')
      have hmul_le := mul_le_mul_of_nonneg_left hi (mul_pos hm_pos hrf_pos).le
      rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hm_pos hrf_pos).ne', one_mul, mul_comm] at hmul_le
      exact (Real.exp_le_exp.mpr hmul_le).trans_eq (Real.exp_log (hp_pos (m i) hm1 (θ i) hsi))
    exact (hev.and hbad).exists.elim fun _ ⟨h1, h2⟩ ↦ h2 h1
  · let η : ℝ := min (ε / 8) 1
    have hη_pos : 0 < η := lt_min (by positivity) one_pos
    have hη1 : η ≤ 1 := min_le_right _ _
    have hrf_pos : 0 < rateFun (s * θs) :=
      rateFun_pos_of_ne_zero hsθs1 (mul_ne_zero hs_ne hθs_pos.ne')
    obtain ⟨δ, hδ0, hδ_ball⟩ := Metric.continuousAt_iff.mp
      ((continuousOn_rateFun.continuousAt (Iio_mem_nhds hsθs1)).comp
        (continuous_const.mul continuous_id).continuousAt)
      (η / 3 * rateFun (s * θs)) (by positivity)
    let d : ℝ := if s = 1 then min (δ / 2) ((1 - θs) / 2) else min (δ / 2) 1
    have hd0 : 0 < d := by
      dsimp only [d]; split_ifs
      · exact lt_min (half_pos hδ0) (half_pos (by rcases hs with rfl | rfl <;> linarith))
      · exact lt_min (half_pos hδ0) one_pos
    have hd_half : d < δ := by
      have h1 : d ≤ δ / 2 := by dsimp only [d]; split_ifs <;> exact min_le_left _ _
      linarith
    have hsd1 : s * (θs + d) < 1 := by
      rcases hs with rfl | rfl
      · have h1 : d ≤ (1 - θs) / 2 := by
          dsimp only [d]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact min_le_right _ _
        linarith
      · linarith
    have hd_up : rateFun (s * (θs + d)) ≤ (1 + η) * rateFun (s * θs) := by
      have hd := hδ_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact hd_half)
      rw [Real.dist_eq, abs_lt] at hd; dsimp only [Function.comp_apply] at hd; nlinarith [hd.2]
    have hd_dn : ∀ x : ℝ, |x - θs| < d → rateFun (s * θs) ≤ (1 + η) * rateFun (s * x) :=
      fun x hx ↦ by
        have hx' := hδ_ball (by rw [Real.dist_eq]; exact hx.trans hd_half)
        rw [Real.dist_eq, abs_lt] at hx'; dsimp only [Function.comp_apply] at hx'
        nlinarith [hx'.1, show (1 : ℝ) ≤ (1 + η) * (1 - η / 3) by nlinarith]
    have hrf_d_pos : 0 < rateFun (s * (θs + d)) :=
      rateFun_pos_of_ne_zero hsd1 (mul_ne_zero hs_ne (by linarith))
    have hgam_ev := ((hp_ld (θs + d) (by linarith) hsd1).comp (hm.mono_left hl'_le)).eventually
      (Ici_mem_nhds (show -(1 + η) * rateFun (s * (θs + d)) < -rateFun (s * (θs + d)) by
        nlinarith))
    have hev : ∀ᶠ i in l',
        Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (s * θ i))) ≤ p (m i) (θ i) := by
      filter_upwards [hgam_ev, hθ_lim.eventually (Metric.ball_mem_nhds θs hd0),
        hθ_pos.filter_mono hl'_le, hC.filter_mono hl'_le,
        (hm.mono_left hl'_le).eventually (eventually_ge_atTop 1)] with i hgi hθi_ball hθi hiC hm1
      have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr hm1
      rw [Real.dist_eq] at hθi_ball
      have hlog_ge : -(1 + η) * ((m i : ℝ) * rateFun (s * (θs + d))) ≤
          Real.log (p (m i) (θs + d)) := by
        have hmul := mul_le_mul_of_nonneg_left hgi hm_pos.le
        dsimp only [Function.comp_apply] at hmul; rw [mul_inv_cancel_left₀ hm_pos.ne'] at hmul
        linarith
      have hrf_i_nn : 0 ≤ rateFun (s * θ i) :=
        rateFun_nonneg (by rcases hs with rfl | rfl <;> linarith)
      have hcoeff : (1 + η) ^ 3 ≤ 1 + ε := by
        have h4 : η ≤ ε / 8 := min_le_left _ _
        nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) hη_pos.le]
      have hrate_comb : (1 + η) * rateFun (s * (θs + d)) ≤ (1 + ε) * rateFun (s * θ i) := calc
        (1 + η) * rateFun (s * (θs + d)) ≤ (1 + η) * ((1 + η) * rateFun (s * θs)) :=
            mul_le_mul_of_nonneg_left hd_up (by linarith)
        _ ≤ (1 + η) * ((1 + η) * ((1 + η) * rateFun (s * θ i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hd_dn _ hθi_ball) (by linarith)) (by linarith)
        _ = (1 + η) ^ 3 * rateFun (s * θ i) := by ring
        _ ≤ (1 + ε) * rateFun (s * θ i) := mul_le_mul_of_nonneg_right hcoeff hrf_i_nn
      calc Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (s * θ i)))
          ≤ Real.exp (-(1 + η) * ((m i : ℝ) * rateFun (s * (θs + d)))) := Real.exp_le_exp.mpr
            (by have := mul_le_mul_of_nonneg_left hrate_comb hm_pos.le; linarith)
        _ ≤ Real.exp (Real.log (p (m i) (θs + d))) := Real.exp_le_exp.mpr hlog_ge
        _ = p (m i) (θs + d) := Real.exp_log (hp_pos (m i) hm1 (θs + d) hsd1)
        _ ≤ p (m i) (θ i) := hp_anti (m i) hm1 _ _ (by linarith [(abs_lt.mp hθi_ball).2])
    exact (hev.and hbad).exists.elim fun _ ⟨h1, h2⟩ ↦ h2 h1

lemma eventually_gammaMeasure_real_gt_ge_exp_rateFun {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_bdd : ∃ C : ℝ, ∀ᶠ i in l, θ i ≤ C)
    (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (-θ i))) ≤
        (gammaMeasure (m i : ℝ) 1).real {x | (m i : ℝ) * (1 + θ i) < x} := by
  obtain ⟨C, hC⟩ := hθ_bdd
  simpa using eventually_antitone_prob_ge_exp_rateFun (s := -1) (C := max C 0) (Or.inr rfl)
    (by linarith [le_max_right C 0]) hm hθ_pos (hC.mono fun _ h ↦ h.trans (le_max_left _ _))
    (fun m₀ t ↦ (gammaMeasure (m₀ : ℝ) 1).real {x | (m₀ : ℝ) * (1 + t) < x})
    (fun m₀ hm₀ t _ ↦ gammaMeasure_real_pos_of_Ioo hm₀
      (L := max ((m₀ : ℝ) * (1 + t)) 0 + 1) (U := max ((m₀ : ℝ) * (1 + t)) 0 + 2)
      (by positivity) (by linarith) fun x hx ↦ by
        dsimp only [Set.mem_ofPred_eq]; linarith [hx.1, le_max_left ((m₀ : ℝ) * (1 + t)) 0])
    (fun m₀ hm₀ t₁ t₂ h12 ↦ by
      let _ : IsProbabilityMeasure (gammaMeasure (m₀ : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm₀) one_pos
      exact measureReal_mono fun x (hx : (m₀ : ℝ) * (1 + t₂) < x) ↦ lt_of_le_of_lt (by gcongr) hx)
    (fun l' _ hl'_le hθ_lim ↦ tendsto_inv_mul_sq_log_gammaMeasure_along_gt (hm.mono_left hl'_le)
      (hθ_pos.filter_mono hl'_le) hθ_lim (hmθ.mono_left hl'_le))
    (fun t ht _ ↦ by simpa using tendsto_inv_mul_log_gammaMeasure_gt ht.le)

lemma eventually_gammaMeasure_real_lt_ge_exp_rateFun {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_lt : ∃ C < (1 : ℝ), ∀ᶠ i in l, θ i ≤ C)
    (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      Real.exp (-(1 + ε) * ((m i : ℝ) * rateFun (θ i))) ≤
        (gammaMeasure (m i : ℝ) 1).real {x | x < (m i : ℝ) * (1 - θ i)} := by
  obtain ⟨C, hC_lt, hC⟩ := hθ_lt
  simpa using eventually_antitone_prob_ge_exp_rateFun (s := 1) (C := C) (Or.inl rfl)
    (by linarith) hm hθ_pos hC
    (fun m₀ t ↦ (gammaMeasure (m₀ : ℝ) 1).real {x | x < (m₀ : ℝ) * (1 - t)})
    (fun m₀ hm₀ t ht1 ↦ gammaMeasure_real_pos_of_Ioo hm₀ (L := (m₀ : ℝ) * (1 - t) / 2)
      (U := (m₀ : ℝ) * (1 - t)) (div_pos (mul_pos (Nat.cast_pos.mpr hm₀) (by linarith)) two_pos)
      (half_lt_self (mul_pos (Nat.cast_pos.mpr hm₀) (by linarith))) fun _ hx ↦ hx.2)
    (fun m₀ hm₀ t₁ t₂ h12 ↦ by
      let _ : IsProbabilityMeasure (gammaMeasure (m₀ : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm₀) one_pos
      exact measureReal_mono fun x (hx : x < (m₀ : ℝ) * (1 - t₂)) ↦ lt_of_lt_of_le hx (by gcongr))
    (fun l' _ hl'_le hθ_lim ↦ tendsto_inv_mul_sq_log_gammaMeasure_along_lt (hm.mono_left hl'_le)
      (hθ_pos.filter_mono hl'_le) hθ_lim (hmθ.mono_left hl'_le))
    (fun t ht0 ht1 ↦ by simpa using tendsto_inv_mul_log_gammaMeasure_lt ht0.le (by linarith))

private lemma le_liminf_inv_mul_rateFun_log_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → ℕ} {r p : ι → ℝ} (hm : Tendsto m l atTop) (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hp_le : ∀ᶠ i in l, p i ≤ 1)
    (hev : ∀ ε > (0 : ℝ), ∀ᶠ i in l, Real.exp (-(1 + ε) * ((m i : ℝ) * r i)) ≤ p i) :
    -1 ≤ Filter.liminf (fun i ↦ ((m i : ℝ) * r i)⁻¹ * Real.log (p i)) l := by
  have hbd : IsBoundedUnder (· ≤ ·) l (fun i ↦ ((m i : ℝ) * r i)⁻¹ * Real.log (p i)) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hm.eventually (eventually_ge_atTop 1), hr_pos, hp_le, hev 1 one_pos] with
      i hm1 hri hpi1 hpi_exp
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr hm1) hri).le)
      (Real.log_nonpos (lt_of_lt_of_le (Real.exp_pos _) hpi_exp).le hpi1)
  rw [← forall_lt_iff_le]; intro b hb
  let b' : ℝ := (b + (-1)) / 2
  refine (show b < b' by dsimp only [b']; linarith).trans_le
    (Filter.le_liminf_of_le hbd.isCoboundedUnder_ge ?_)
  filter_upwards [hm.eventually (eventually_ge_atTop 1), hr_pos,
    hev (-1 - b') (by dsimp only [b']; linarith)] with i hm1 hri hpi_exp
  have hmri : 0 < (m i : ℝ) * r i := mul_pos (Nat.cast_pos.mpr hm1) hri
  have hlog := Real.log_le_log (Real.exp_pos _) hpi_exp; rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hmri.le)
  rwa [show ((m i : ℝ) * r i)⁻¹ * (-(1 + (-1 - b')) * ((m i : ℝ) * r i)) = b' by
    field_simp [hmri.ne']; ring] at hmul

lemma liminf_inv_mul_rateFun_log_gammaMeasure_gt {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → ℕ} {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_bdd : ∃ C : ℝ, ∀ᶠ i in l, θ i ≤ C)
    (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    -1 ≤ Filter.liminf (fun i ↦ ((m i : ℝ) * rateFun (-θ i))⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | (m i : ℝ) * (1 + θ i) < x})) l := by
  refine le_liminf_inv_mul_rateFun_log_of_eventually hm
    (hθ_pos.mono fun _ h ↦ rateFun_pos_of_ne_zero (by linarith) (neg_ne_zero.mpr h.ne')) ?_
    (eventually_gammaMeasure_real_gt_ge_exp_rateFun hm hθ_pos hθ_bdd hmθ)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with i hm1
  let _ : IsProbabilityMeasure (gammaMeasure (m i : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm1) one_pos
  exact measureReal_le_one

lemma liminf_inv_mul_rateFun_log_gammaMeasure_lt {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → ℕ} {θ : ι → ℝ} (hm : Tendsto m l atTop) (hθ_pos : ∀ᶠ i in l, 0 < θ i)
    (hθ_lt : ∃ C < (1 : ℝ), ∀ᶠ i in l, θ i ≤ C)
    (hmθ : Tendsto (fun i ↦ (m i : ℝ) * (θ i) ^ 2) l atTop) :
    -1 ≤ Filter.liminf (fun i ↦ ((m i : ℝ) * rateFun (θ i))⁻¹ *
        Real.log ((gammaMeasure (m i : ℝ) 1).real {x | x < (m i : ℝ) * (1 - θ i)})) l := by
  obtain ⟨C, hC_lt, hC⟩ := hθ_lt
  refine le_liminf_inv_mul_rateFun_log_of_eventually hm
    ((hθ_pos.and hC).mono fun _ ⟨h0, hC'⟩ ↦ rateFun_pos_of_ne_zero (hC'.trans_lt hC_lt) h0.ne')
    ?_ (eventually_gammaMeasure_real_lt_ge_exp_rateFun hm hθ_pos ⟨C, hC_lt, hC⟩ hmθ)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with i hm1
  let _ : IsProbabilityMeasure (gammaMeasure (m i : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm1) one_pos
  exact measureReal_le_one

/-! ### 4. Speed Equivalences, Signed Rate-Ratio Limits, and Rényi Transport -/

lemma tendsto_mul_sq_atTop_iff_tendsto_inv_sqrt_div_zero {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hθ : ∀ᶠ n in atTop, 0 < θ n) :
    Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop ↔
      Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹ / θ n) atTop (𝓝 0) := by
  have heq : ∀ᶠ n in atTop,
      ((Real.sqrt (k n : ℝ))⁻¹ / θ n) ^ 2 = ((k n : ℝ) * (θ n) ^ 2)⁻¹ := by
    filter_upwards [hk.eventually (eventually_ge_atTop 1), hθ] with n _ _
    rw [div_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
  have hnn : ∀ᶠ n in atTop, 0 ≤ (Real.sqrt (k n : ℝ))⁻¹ / θ n :=
    hθ.mono fun n hθn ↦ div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hθn.le
  constructor
  · intro h
    have hsq : Tendsto (fun n ↦ ((Real.sqrt (k n : ℝ))⁻¹ / θ n) ^ 2) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp h).congr' (heq.mono fun _ e ↦ e.symm)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr'
      (hnn.mono fun n hn ↦ Real.sqrt_sq hn)
  · intro h
    have hsq0 : Tendsto (fun n ↦ ((Real.sqrt (k n : ℝ))⁻¹ / θ n) ^ 2) atTop (𝓝 0) := by
      simpa using h.pow 2
    have hsq : Tendsto (fun n ↦ ((k n : ℝ) * (θ n) ^ 2)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hsq0.congr' heq) ?_
      filter_upwards [hk.eventually (eventually_ge_atTop 1), hθ] with n hk1 hθn
      exact Set.mem_Ioi.mpr (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hk1) (sq_pos_of_pos hθn)))
    exact (tendsto_inv_nhdsGT_zero.comp hsq).congr' (Eventually.of_forall fun n ↦ inv_inv _)

lemma tendsto_mul_sq_atTop_iff_tendsto_rpow_div_zero {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hθ : ∀ᶠ n in atTop, 0 < θ n) :
    Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop ↔
      Tendsto (fun n ↦ ((k n : ℝ) ^ (-(1 / 2 : ℝ))) / θ n) atTop (𝓝 0) := by
  rw [tendsto_mul_sq_atTop_iff_tendsto_inv_sqrt_div_zero hk hθ]
  exact tendsto_congr' (Eventually.of_forall fun n ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)])

lemma tendsto_rateFun_signed_div_of_bounded {ι : Type*} {l : Filter ι} {θ θ' : ι → ℝ}
    {C s : ℝ} (hs : s = 1 ∨ s = -1) (hsC : s * C < 1)
    (hθ_pos : ∀ᶠ i in l, 0 < θ i) (hC : ∀ᶠ i in l, θ i ≤ C)
    (hratio : Tendsto (fun i ↦ θ' i / θ i) l (𝓝 1)) :
    Tendsto (fun i ↦ rateFun (s * θ' i) / rateFun (s * θ i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  refine eventually_of_clusterPt_Icc
    (by filter_upwards [hθ_pos, hC] with i hi1 hi2; exact ⟨hi1.le, hi2⟩)
    fun θs hθs l' hl' hl'_le hθ_lim hbad ↦ ?_
  have hlim : Tendsto (fun i ↦ rateFun (s * θ' i) / rateFun (s * θ i)) l' (𝓝 1) := by
    rcases hs with rfl | rfl
    · simpa using tendsto_rateFun_div_of_tendsto hθs.1 (by linarith [hθs.2]) hθ_lim
        (hθ_pos.filter_mono hl'_le) (hratio.mono_left hl'_le)
    · simpa using tendsto_rateFun_neg_div_of_tendsto hθs.1 hθ_lim
        (hθ_pos.filter_mono hl'_le) (hratio.mono_left hl'_le)
  exact ((hlim.eventually (Metric.ball_mem_nhds 1 hε)).and hbad).exists.elim fun _ ⟨h1, h2⟩ ↦
    h2 h1

lemma prob_rvLaw_hillStatFin_eq_renyi {U : ℝ → ℝ} (hmono : MonotoneOn U (Set.Ioi 1))
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U) {x : Fin n → ℝ | hillStatFin k x ∈ S} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | renyiHillStat (tailRestrict U) n k δ ∈ S} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have hae_pos : ∀ᵐ δ ∂μE, ∀ j : Fin n, 0 < δ j :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
  have hae_eq : renyiHillStat U n k =ᵐ[μE] renyiHillStat (tailRestrict U) n k := by
    filter_upwards [hae_pos] with δ hδ
    rw [renyiHillStat_apply, renyiHillStat_apply]
    have hE_pos : ∀ {i : ℕ}, 1 ≤ i → i ≤ n → 0 < renyiOrderDec n δ i := fun {i} hi1 _ ↦ by
      rw [renyiOrderDec_def]
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin n ↦ if i ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0)
        (fun j _ ↦ by split_ifs <;> [exact div_nonneg (hδ j).le (by positivity); exact le_rfl])
        (Finset.mem_univ (⟨i - 1, by omega⟩ : Fin n))
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (by dsimp only; omega)).elim)] at hsingle
      exact (div_pos (hδ ⟨i - 1, by omega⟩) (by positivity)).trans_le hsingle
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have h1i := Real.one_lt_exp_iff.mpr (hE_pos hi'.1 (hi'.2.trans hkn))
    have h1k := Real.one_lt_exp_iff.mpr (hE_pos hk hkn)
    rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h h1i).elim),
      tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h h1k).elim)]
  have h1 : (Measure.pi fun _ : Fin n ↦ rvLaw U) {x : Fin n → ℝ | hillStatFin k x ∈ S} =
      ((Measure.pi fun _ : Fin n ↦ rvLaw U).map (hillStatFin k)) S := by
    rw [Measure.map_apply (measurable_hillStatFin n k) hS]; rfl
  have h2 : ((Measure.pi fun _ : Fin n ↦ rvLaw U).map (hillStatFin k)) S =
      (μE.map (renyiHillStat (tailRestrict U) n k)) S := by
    rw [map_hillStatFin_rvLaw_eq_map_renyi hmono hk hkn,
      show (fun δ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
          Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k)))) =
        renyiHillStat U n k from funext (renyiHillStat_apply U n k),
      Measure.map_congr hae_eq]
  rw [h1, h2, Measure.map_apply (measurable_renyiHillStat (measurable_tailRestrict hmono) n k) hS]
  rfl

lemma expMeasure_renyiOrderDec_lt_eq (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (b : ℝ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ : Fin n → ℝ | renyiOrderDec n δ k < b} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) {e : Fin n → ℝ | decOrderStatFin e k < b} := by
  let idx : Fin n := ⟨k - 1, by omega⟩
  have hid : (idx.1 + 1) = k := Nat.sub_add_cancel hk1
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have hm_set : MeasurableSet {y : Fin n → ℝ | y idx < b} :=
    measurableSet_lt (measurable_pi_apply idx) measurable_const
  have h1 : μE {δ : Fin n → ℝ | renyiOrderDec n δ k < b} =
      (μE.map (fun δ (i : Fin n) ↦ renyiOrderDec n δ (i.1 + 1))) {y : Fin n → ℝ | y idx < b} := by
    rw [Measure.map_apply (measurable_renyiOrderDec_tuple n) hm_set]
    simp only [Set.preimage_ofPred_eq, hid]
  have h2 : μE {e : Fin n → ℝ | decOrderStatFin e k < b} =
      (μE.map (fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1))) {y : Fin n → ℝ | y idx < b} := by
    rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1))
      hm_set]
    simp only [Set.preimage_ofPred_eq, hid]
  rw [h1, h2, map_renyiOrderDec_expMeasure_eq_map_decOrderStat n]

end Papers.arxiv_2609_31127
