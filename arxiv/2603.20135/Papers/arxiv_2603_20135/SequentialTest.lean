module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20135.SequentialNull
public import Papers.arxiv_2603_20135.TrainingDefs

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Sequential Power-One Guarantee and Non-Asymptotic Expected Stopping Time

Concentration events, UCB argmax and mixture regret bounds, and level-$\alpha$, power-one, and
$\mathcal{O}(\log(1 / (\alpha \Delta_\theta)) / \Delta_\theta^2)$ expected stopping time bounds
under standard Lean axioms from Section 3.1.2 (Theorem 3.2), Remark 5.3, and Appendix B
(Lemmas B.1–B.4) of Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential
Hypothesis Testing* (`arXiv:2603.20135v1`).

## Main declarations

* Concentration events and tail bounds: `empiricalRadius`, `martingaleRadius`, `empiricalBandEvent`,
  `payoffMartingaleEvent`, `measureReal_empiricalBandEvent_ge`,
  `measureReal_payoffMartingaleEvent_ge`, `tsum_measureReal_empiricalBandEvent_compl_le`,
  `tsum_measureReal_payoffMartingaleEvent_compl_le`.
* UCB argmax drift, payoff concentration, and mixture regret:
  `sum_Icc_one_div_sqrt_le`, `mean_confusionLabelNullDiff_ge_of_mem_empiricalBandEvent`,
  `mean_classifierBetPayoff_le_sqrt18_of_mem_events`, `payoffConcentrationHorizon`,
  `log_classifierWealthProcess_div_ge_div32`.
* Expected stopping time, power-one validity, and joint offline–online stopping bridge:
  `toReal_lintegral_classifierStoppingTime_le_log_add`,
  `exists_toReal_lintegral_classifierStoppingTime_le`, `classifierStoppingTime_alt_eq_one`,
  `classifierStoppingTime_levelAlpha_powerOne_and_expected`,
  `isLevelAlphaPowerOne_classifierStoppingTime`,
  `isClassifierSeqTest_classifierStoppingTime`.

## Source correspondence

* Section 3.1.2, Theorem 3.2, Section 5.1, Remark 5.3, and Appendix B, Lemmas B.1–B.4: all main
  declarations above.

## Formalization Notes

* Lemma B.2 (`\label{lemma:sequential-test-2}`, `arXiv:2603.20135v1`) uses
  $\sum_{i=1}^n 1/\sqrt{i} \le \sqrt{n}$; using $\sum_{k=1}^{n-1} 1/\sqrt{k} \le 2\sqrt{n-1} - 1$
  (`sum_Icc_one_div_sqrt_le`) introduces a factor $2$ before $\sqrt{2\log(2n^3)/n}$ in Lemma B.2
  and $\sqrt{18\log(2n^3)/n}$ in Lemma B.3 / Remark 5.3
  (`mean_classifierBetPayoff_le_sqrt18_of_mem_events`, `payoffConcentrationHorizon`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Concentration radii and good events -/
/-- Empirical concentration radius $b_t^{(n)} = \sqrt{\log(2 n^3) / (2 t)}$. -/
noncomputable def empiricalRadius (n t : ℕ) : ℝ := √(Real.log (2 * (n : ℝ) ^ 3) / (2 * (t : ℝ)))
theorem empiricalRadius_def (n t : ℕ) : empiricalRadius n t = √(Real.log (2 * (n : ℝ) ^ 3) / (2 *
    (t : ℝ))) := rfl
/-- Martingale concentration radius $c_n = \sqrt{2 \log(2 n^2) / n}$. -/
noncomputable def martingaleRadius (n : ℕ) : ℝ := √(2 * Real.log (2 * (n : ℝ) ^ 2) / (n : ℝ))
theorem martingaleRadius_def (n : ℕ) : martingaleRadius n = √(2 * Real.log (2 * (n : ℝ) ^ 2) / (n :
    ℝ)) := rfl

section ConcentrationEvents
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
/-- Uniform empirical confusion-band event $E_n$ across rounds $1 \le t \le n$ and labels $j$. -/
def empiricalBandEvent (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (θ : Fin (L + 1)) (n :
    ℕ) : Set (ℕ → 𝒳) := {X | ∀ t, 1 ≤ t → t ≤ n → ∀ j, |empiricalLabelProb g X t j - confusionProb
    P g θ j| ≤ empiricalRadius n t}
theorem empiricalBandEvent_def (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (θ : Fin (L +
    1)) (n : ℕ) : empiricalBandEvent P g θ n = {X | ∀ t, 1 ≤ t → t ≤ n → ∀ j, |empiricalLabelProb g
    X t j - confusionProb P g θ j| ≤ empiricalRadius n t} := rfl
@[simp, grind =] theorem mem_empiricalBandEvent_iff {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L +
    1)} {θ : Fin (L + 1)} {n : ℕ} {X : ℕ → 𝒳} : X ∈ empiricalBandEvent P g θ n ↔ ∀ t, 1 ≤ t → t ≤ n
    → ∀ j, |empiricalLabelProb g X t j - confusionProb P g θ j| ≤ empiricalRadius n t := Iff.rfl
/-- Martingale concentration event $F_n$ for the centered average betting payoff. -/
def payoffMartingaleEvent (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (θ : Fin (L + 1)) (n
    : ℕ) : Set (ℕ → 𝒳) := {X | |(n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, (classifierBetPayoff g X s +
    confusionLabelNullDiff P g θ (empiricalArgmax g X s))| ≤ martingaleRadius n}
theorem payoffMartingaleEvent_def (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (θ : Fin (L +
    1)) (n : ℕ) : payoffMartingaleEvent P g θ n = {X | |(n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
    (classifierBetPayoff g X s + confusionLabelNullDiff P g θ (empiricalArgmax g X s))| ≤
    martingaleRadius n} := rfl
@[simp, grind =] theorem mem_payoffMartingaleEvent_iff {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin
    (L + 1)} {θ : Fin (L + 1)} {n : ℕ} {X : ℕ → 𝒳} : X ∈ payoffMartingaleEvent P g θ n ↔ |(n : ℝ)⁻¹
    * ∑ s ∈ Finset.range n, (classifierBetPayoff g X s + confusionLabelNullDiff P g θ
    (empiricalArgmax g X s))| ≤ martingaleRadius n := Iff.rfl
end ConcentrationEvents

/-! ### Hoeffding, sub-Gaussian tail, and zeta summability bounds -/

section ConcentrationProofs
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ} (P : Fin (L + 1) → Measure 𝒳)
  {g : 𝒳 → Fin (L + 1)}
private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} {δ : ℝ} (hB : μ.real Aᶜ ≤ δ) : 1 - δ ≤ μ.real A := by
  linarith [(probReal_univ (μ := μ)).symm.le.trans ((measureReal_mono (Set.union_compl_self
    A).symm.subset).trans (measureReal_union_le A Aᶜ))]
/-- Complement bound `(onlineMeasure P θ).real (empiricalBandEvent P g θ n)ᶜ ≤ (L + 1) / n ^ 2`. -/
theorem measureReal_empiricalBandEvent_compl_le (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {n : ℕ} (hn : 1 ≤ n) : (onlineMeasure P θ).real
    (empiricalBandEvent P g θ n)ᶜ ≤ ((L : ℝ) + 1) / (n : ℝ) ^ 2 := by
  let μ := onlineMeasure P θ
  let bad (t : ℕ) (j : Fin (L + 1)) : Set (ℕ → 𝒳) := {X | empiricalRadius n t < |empiricalLabelProb
    g X t j - confusionProb P g θ j|}
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) ^ 3) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn); linarith)
  have hsingle (t : ℕ) (ht1 : 1 ≤ t) (j : Fin (L + 1)) : μ.real (bad t j) ≤ 1 / (n : ℝ) ^ 3 := by
    let Z : Fin t → (ℕ → 𝒳) → ℝ := fun i X ↦ if g (X i.val) = j then 1 else 0
    have hm_ind : Measurable (fun x : 𝒳 ↦ if g x = j then (1 : ℝ) else 0) := Measurable.ite (hg
      (measurableSet_singleton j)) measurable_const measurable_const
    have hind : iIndepFun Z μ := ((iIndepFun_onlineStream P θ).precomp Fin.val_injective).comp (fun
      _ x ↦ if g x = j then (1 : ℝ) else 0) fun _ ↦ hm_ind
    have hZ_b (i : Fin t) : ∀ᵐ X ∂μ, Z i X ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun _ ↦ by dsimp [Z]; split_ifs <;> constructor <;> norm_num
    have hsq : ∑ _i : Fin t, ((1 : ℝ) - 0) ^ 2 = (t : ℝ) := by simp
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding ht1 hind (fun i ↦
      hm_ind.comp (measurable_pi_apply i.val)) hZ_b (hsq ▸ ht_pos) (Real.sqrt_nonneg _) (t :=
      empiricalRadius n t)
    have hmean : (t : ℝ)⁻¹ * ∑ i : Fin t, ∫ X, Z i X ∂μ = confusionProb P g θ j := by
      simp_rw [show ∀ i : Fin t, ∫ X, Z i X ∂μ = confusionProb P g θ j from fun i ↦
        integral_indicator_onlineStream_eq_confusionProb P hg θ i.val j, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ ht_pos.ne']
    have hsub : bad t j ⊆ {X | empiricalRadius n t ≤ |((t : ℝ)⁻¹ * ∑ i : Fin t, Z i X) - ((t : ℝ)⁻¹
      * ∑ i : Fin t, ∫ X', Z i X' ∂μ)|} := by
      intro X hX; simp only [bad, Set.mem_ofPred_eq] at hX ⊢
      rw [hmean, Fin.sum_univ_eq_sum_range (fun s ↦ if g (X s) = j then (1 : ℝ) else 0) t, ←
        empiricalLabelProb_of_ne_zero g X (Nat.pos_iff_ne_zero.mp ht1) j]; exact hX.le
    refine (measureReal_mono hsub).trans (hhoef.trans_eq ?_)
    rw [hsq, empiricalRadius_def, Real.sq_sqrt (div_nonneg hlog_nn (by positivity)), show -2 * (t :
      ℝ) ^ 2 * (Real.log (2 * (n : ℝ) ^ 3) / (2 * (t : ℝ))) / (t : ℝ) = -Real.log (2 * (n : ℝ) ^ 3)
      by field_simp, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hcompl : (empiricalBandEvent P g θ n)ᶜ ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (L + 1))), ⋃ t ∈ Finset.Icc 1 n, bad t j := fun X hX ↦ by
    simp only [Set.mem_compl_iff, mem_empiricalBandEvent_iff, not_forall, exists_prop, not_le] at hX
    obtain ⟨t, ht1, htn, j, hlt⟩ := hX
    exact Set.mem_biUnion (Finset.mem_univ j) (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ht1, htn⟩) hlt)
  refine ((measureReal_mono hcompl (measure_ne_top μ _)).trans (((measureReal_biUnion_finset_le _ _)
    |>.trans (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)).trans
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t ht ↦
      hsingle t (Finset.mem_Icc.mp ht).1 j))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp
/-- Lower-tail bound `1 - (L + 1) / n ^ 2 ≤ (onlineMeasure P θ).real (empiricalBandEvent P g θ n)`.
-/
theorem measureReal_empiricalBandEvent_ge (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {n : ℕ} (hn : 1 ≤ n) : 1 - ((L : ℝ) + 1) / (n : ℝ) ^ 2 ≤
    (onlineMeasure P θ).real (empiricalBandEvent P g θ n) := measureReal_compl_ge_one_sub
    (measureReal_empiricalBandEvent_compl_le P hg θ hn)
/-- Complement bound `(onlineMeasure P θ).real (payoffMartingaleEvent P g θ n)ᶜ ≤ 1 / n ^ 2`. -/
theorem measureReal_payoffMartingaleEvent_compl_le (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {n : ℕ} (hn : 1 ≤ n) : (onlineMeasure P θ).real
    (payoffMartingaleEvent P g θ n)ᶜ ≤ 1 / (n : ℝ) ^ 2 := by
  let S : (ℕ → 𝒳) → ℝ := fun X ↦ ∑ s ∈ Finset.range n, (classifierBetPayoff g X s +
    confusionLabelNullDiff P g θ (empiricalArgmax g X s))
  have hsubG := hasSubgaussianMGF_sum_payoffMartingaleDiff P hg θ n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) ^ 2) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hn); linarith)
  let ε : ℝ := (n : ℝ) * martingaleRadius n
  have hε : 0 ≤ ε := mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
  have hset : (payoffMartingaleEvent P g θ n)ᶜ ⊆ {X | ε ≤ S X} ∪ {X | ε ≤ (-S) X} := fun X hX ↦ by
    have hlt := not_le.mp (mt mem_payoffMartingaleEvent_iff.mpr hX)
    rw [abs_mul, abs_inv, abs_of_pos hn_pos] at hlt
    exact (le_abs.mp ((lt_inv_mul_iff₀ hn_pos).mp hlt).le).elim Or.inl Or.inr
  have hp₁ : (onlineMeasure P θ).real {X | ε ≤ S X} ≤ Real.exp (-ε ^ 2 / (2 * (n : ℝ))) := by
    simpa using hsubG.measure_ge_le hε
  have hp₂ : (onlineMeasure P θ).real {X | ε ≤ (-S) X} ≤ Real.exp (-ε ^ 2 / (2 * (n : ℝ))) := by
    simpa using hsubG.neg.measure_ge_le hε
  refine ((measureReal_mono hset).trans ((measureReal_union_le _ _).trans
    (add_le_add hp₁ hp₂))).trans_eq ?_
  have hexp : -ε ^ 2 / (2 * (n : ℝ)) = -Real.log (2 * (n : ℝ) ^ 2) := by
    dsimp [ε]; rw [martingaleRadius_def, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two
      hlog_nn) hn_pos.le)]; field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]; field_simp; ring
/-- Lower-tail bound `1 - 1 / n ^ 2 ≤ (onlineMeasure P θ).real (payoffMartingaleEvent P g θ n)`. -/
theorem measureReal_payoffMartingaleEvent_ge (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {n : ℕ} (hn : 1 ≤ n) : 1 - 1 / (n : ℝ) ^ 2 ≤ (onlineMeasure P
    θ).real (payoffMartingaleEvent P g θ n) := measureReal_compl_ge_one_sub
    (measureReal_payoffMartingaleEvent_compl_le P hg θ hn)
private lemma hasSum_inv_succ_sq : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6)
    := by
  rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1]; simpa using hasSum_zeta_two
private lemma summable_and_tsum_le_pi_sq {f : ℕ → ℝ} {c : ℝ} (h0 : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤
    c / ((n + 1 : ℕ) : ℝ) ^ 2) : Summable f ∧ (∑' n, f n) ≤ c * Real.pi ^ 2 / 6 := by
  have hdom := hasSum_inv_succ_sq.mul_left c
  have hle' (n : ℕ) : f n ≤ c * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := (hle n).trans_eq (div_eq_mul_one_div
    _ _)
  have hs : Summable f := Summable.of_nonneg_of_le h0 hle' hdom.summable
  exact ⟨hs, (Summable.tsum_le_tsum hle' hs hdom.summable).trans_eq (by rw [hdom.tsum_eq]; ring)⟩
/-- Summability of `(onlineMeasure P θ).real (empiricalBandEvent P g θ (n + 1))ᶜ`. -/
theorem summable_measureReal_empiricalBandEvent_compl (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : Summable (fun n : ℕ ↦ (onlineMeasure P θ).real
    (empiricalBandEvent P g θ (n + 1))ᶜ) := (summable_and_tsum_le_pi_sq (fun _ ↦
    measureReal_nonneg) fun n ↦ measureReal_empiricalBandEvent_compl_le P hg θ (Nat.le_add_left 1
    n)).1
/-- Basel series upper bound `≤ ((L : ℝ) + 1) * Real.pi ^ 2 / 6` for `(empiricalBandEvent)ᶜ`. -/
theorem tsum_measureReal_empiricalBandEvent_compl_le (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : (∑' n : ℕ, (onlineMeasure P θ).real (empiricalBandEvent P g θ (n
    + 1))ᶜ) ≤ ((L : ℝ) + 1) * Real.pi ^ 2 / 6 := (summable_and_tsum_le_pi_sq (fun _ ↦
    measureReal_nonneg) fun n ↦ measureReal_empiricalBandEvent_compl_le P hg θ (Nat.le_add_left 1
    n)).2
/-- Summability of `(onlineMeasure P θ).real (payoffMartingaleEvent P g θ (n + 1))ᶜ`. -/
theorem summable_measureReal_payoffMartingaleEvent_compl (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : Summable (fun n : ℕ ↦ (onlineMeasure P θ).real
    (payoffMartingaleEvent P g θ (n + 1))ᶜ) := (summable_and_tsum_le_pi_sq (fun _ ↦
    measureReal_nonneg) fun n ↦ measureReal_payoffMartingaleEvent_compl_le P hg θ (Nat.le_add_left
    1 n)).1
/-- Basel series upper bound `≤ Real.pi ^ 2 / 6` for `(payoffMartingaleEvent)ᶜ`. -/
theorem tsum_measureReal_payoffMartingaleEvent_compl_le (hg : Measurable g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : (∑' n : ℕ, (onlineMeasure P θ).real (payoffMartingaleEvent P g θ
    (n + 1))ᶜ) ≤ Real.pi ^ 2 / 6 := ((summable_and_tsum_le_pi_sq (fun _ ↦ measureReal_nonneg) fun n
    ↦ measureReal_payoffMartingaleEvent_compl_le P hg θ (Nat.le_add_left 1 n)).2).trans_eq (by
    ring)
end ConcentrationProofs

/-! ### Plug-in argmax regret and average betting payoff drift -/

section ArgmaxAndPayoffDrift
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ} {P : Fin (L + 1) → Measure 𝒳}
  {g : 𝒳 → Fin (L + 1)}
/-- Telescoping bound `∑ k ∈ Finset.Icc 1 (n - 1), 1 / √(k : ℝ) ≤ 2 * √((n : ℝ) - 1) - 1`. -/
theorem sum_Icc_one_div_sqrt_le {n : ℕ} (hn : 2 ≤ n) : (∑ k ∈ Finset.Icc 1 (n - 1), 1 / √(k : ℝ)) ≤
    2 * √((n : ℝ) - 1) - 1 := by
  have haux : ∀ m : ℕ, 1 ≤ m → (∑ k ∈ Finset.Icc 1 m, 1 / √(k : ℝ)) ≤ 2 * √(m : ℝ) - 1 := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp; norm_num
    | succ m _ ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]; let a := √((m + 1 : ℕ) : ℝ); let b := √(m : ℝ)
      have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hab : (a + b) * (a - b) = 1 := by
        dsimp [a, b]; rw [← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hid : 2 * (a - b) * a - (a + b) * (a - b) = (a - b) ^ 2 := by ring
      have hstep : 1 / a ≤ 2 * (a - b) := (div_le_iff₀ ha).mpr (by linarith [hab, hid, sq_nonneg (a
        - b)])
      dsimp [a, b] at hstep; linarith
  simpa only [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    using haux (n - 1) (by omega)
/-- On `empiricalBandEvent P g θ n` (`1 ≤ n`), average conditional drift is at least
`confusionNullGap P g θ - 2 * √(2 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ))`. -/
theorem mean_confusionLabelNullDiff_ge_of_mem_empiricalBandEvent {θ : Fin (L + 1)} {n : ℕ} (hn : 1
    ≤ n) {X : ℕ → 𝒳} (hX : X ∈ empiricalBandEvent P g θ n) : confusionNullGap P g θ - 2 * √(2 *
    Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
    confusionLabelNullDiff P g θ (empiricalArgmax g X s) := by
  let L₃ : ℝ := Real.log (2 * (n : ℝ) ^ 3); let A : ℝ := √(2 * L₃)
  let Δ := confusionNullGap P g θ; let d := confusionLabelNullDiff P g θ
  let reg (s : ℕ) : ℝ := Δ - d (empiricalArgmax g X s)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h2n3_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn); linarith
  have hA_gt1 : 1 < A := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (lt_of_lt_of_le (by
    linarith) (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two h2n3_ge2) zero_le_two))
  have hrad (s : ℕ) : 2 * empiricalRadius n s = A * (1 / √(s : ℝ)) := by
    have hL₃_nn : 0 ≤ L₃ := Real.log_nonneg (by linarith)
    rw [← Real.sqrt_sq zero_le_two, empiricalRadius_def, ← Real.sqrt_mul (by positivity),
      show 2 ^ 2 * (L₃ / (2 * (s : ℝ))) = 2 * L₃ / (s : ℝ) by field_simp,
      Real.sqrt_div (by positivity), mul_one_div]
  have hs0 : reg 0 ≤ 1 + A / 2 := by
    have hemp1 : empiricalLabelProb g X 1 θ ≤ 1 := by
      rw [empiricalLabelProb_of_ne_zero g X one_ne_zero θ, Finset.range_one, Finset.sum_singleton]
      split_ifs <;> norm_num
    have hr1 := hrad 1; simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one] at hr1
    dsimp only [reg, Δ, d]; rw [empiricalArgmax_zero, confusionLabelNullDiff_zero, sub_zero,
      confusionNullGap_def]
    linarith [confusionProb_nonneg P g θ 0, hemp1, (abs_sub_le_iff.mp (hX 1 le_rfl hn θ)).2, hr1]
  have hsum_reg : ∑ s ∈ Finset.range n, reg s ≤ 2 * A * √(n : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | h2le
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, mul_one]
      linarith
    · rw [show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      have hterm : ∀ s ∈ Finset.Icc 1 (n - 1), reg s ≤ A * (1 / √(s : ℝ)) := fun s hs ↦ by
        obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs; let js := empiricalArgmax g X s
        have harg : empiricalLabelProb g X s θ ≤ empiricalLabelProb g X s js :=
          le_apply_smallestArgmax (empiricalLabelProb g X s) θ
        have hdiff : reg s = confusionProb P g θ θ - confusionProb P g θ js := by
          dsimp only [reg, Δ, d, js]; rw [confusionNullGap_def, confusionLabelNullDiff_def]; ring
        linarith [(abs_sub_le_iff.mp (hX s hs1 (by omega) θ)).2, (abs_sub_le_iff.mp (hX s hs1 (by
          omega) js)).1, hrad s]
      have h16 : (16 : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ zero_le_two (Nat.ofNat_le_cast.mpr h2le : (2 : ℝ) ≤ n) 3; linarith
      have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have hA_gt2 : 2 < A := (Real.sqrt_sq zero_le_two).symm.trans_lt (Real.sqrt_lt_sqrt (by
        positivity) (by linarith [Real.log_le_log (by norm_num) h16]))
      have hsum_s := (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (sum_Icc_one_div_sqrt_le h2le) (Real.sqrt_nonneg _)))
      nlinarith [hs0, hsum_s, hA_gt2, Real.sqrt_le_sqrt (by linarith : (n : ℝ) - 1 ≤ n)]
  have hsum_id : ∑ s ∈ Finset.range n, reg s = (n : ℝ) * Δ - ∑ s ∈ Finset.range n, d
    (empiricalArgmax g X s) := by
    dsimp only [reg]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiv_eq : (n : ℝ)⁻¹ * (2 * A * √(n : ℝ)) = 2 * √(2 * L₃ / (n : ℝ)) := by
    have hL₃_nn : 0 ≤ L₃ := Real.log_nonneg (by linarith)
    have hpos_sq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc (n : ℝ)⁻¹ * (2 * A * √(n : ℝ))
        = (√(n : ℝ) * √(n : ℝ))⁻¹ * (2 * √(2 * L₃) * √(n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = 2 * √(2 * L₃ / (n : ℝ)) := by rw [Real.sqrt_div (by positivity)]; field_simp
  have hmul_le := mul_le_mul_of_nonneg_left (hsum_id ▸ hsum_reg) (inv_nonneg.mpr hn_pos.le)
  rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne', hdiv_eq] at hmul_le; dsimp [Δ, d] at hmul_le
  linarith
/-- Two-radical average betting payoff upper bound on `E_n ∩ F_n` (`1 ≤ n`). -/
theorem mean_classifierBetPayoff_le_add_of_mem_events {θ : Fin (L + 1)} {n : ℕ} (hn : 1 ≤ n) {X : ℕ
    → 𝒳} (hX : X ∈ empiricalBandEvent P g θ n ∩ payoffMartingaleEvent P g θ n) : (n : ℝ)⁻¹ * (∑ s ∈
    Finset.range n, classifierBetPayoff g X s) ≤ -confusionNullGap P g θ + 2 * √(2 * Real.log (2 *
    (n : ℝ) ^ 3) / (n : ℝ)) + √(2 * Real.log (2 * (n : ℝ) ^ 2) / (n : ℝ)) := by
  have hb2 := mean_confusionLabelNullDiff_ge_of_mem_empiricalBandEvent hn hX.1
  have hfn := (abs_le.mp (mem_payoffMartingaleEvent_iff.mp hX.2)).2
  rw [Finset.sum_add_distrib, mul_add, martingaleRadius_def] at hfn; linarith
/-- Consolidated `√(18 * Real.log (2 * n ^ 3) / n)` payoff bound on `E_n ∩ F_n` (`1 ≤ n`). -/
theorem mean_classifierBetPayoff_le_sqrt18_of_mem_events {θ : Fin (L + 1)} {n : ℕ} (hn : 1 ≤ n) {X
    : ℕ → 𝒳} (hX : X ∈ empiricalBandEvent P g θ n ∩ payoffMartingaleEvent P g θ n) : (n : ℝ)⁻¹ * (∑
    s ∈ Finset.range n, classifierBetPayoff g X s) ≤ -confusionNullGap P g θ + √(18 * Real.log (2 *
    (n : ℝ) ^ 3) / (n : ℝ)) := by
  have h1 := mean_classifierBetPayoff_le_add_of_mem_events hn hX
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_le : Real.log (2 * (n : ℝ) ^ 2) ≤ Real.log (2 * (n : ℝ) ^ 3) := Real.log_le_log (by
    positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  have hsq : √(2 * Real.log (2 * (n : ℝ) ^ 2) / (n : ℝ)) ≤ √(2 * Real.log (2 * (n : ℝ) ^ 3) / (n :
    ℝ)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h3 : 3 * √(2 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) = √(18 * Real.log (2 * (n : ℝ) ^ 3) /
    (n : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  linarith
end ArgmaxAndPayoffDrift

/-! ### Deterministic concentration and regret horizons -/
/-- Smallest positive horizon $N_0(\Delta)$ with $\sqrt{18 \log(2 n^3) / n} \le \Delta / 2$. -/
noncomputable def payoffConcentrationHorizon (Δ : ℝ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, √(18 *
    Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ Δ / 2}
theorem payoffConcentrationHorizon_def (Δ : ℝ) : payoffConcentrationHorizon Δ = sInf {m : ℕ | 1 ≤ m
    ∧ ∀ n ≥ m, √(18 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ Δ / 2} := rfl
/-- Smallest positive horizon $N_1(\Delta)$ above which $2 \log n / n \le \Delta^2 / 32$. -/
noncomputable def regretHorizon (Δ : ℝ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, 2 * Real.log (n : ℝ)
    / (n : ℝ) ≤ Δ ^ 2 / 32}
theorem regretHorizon_def (Δ : ℝ) : regretHorizon Δ = sInf {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, 2 * Real.log
    (n : ℝ) / (n : ℝ) ≤ Δ ^ 2 / 32} := rfl

section HorizonBounds
private lemma log_le_log_add_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) : Real.log x ≤ Real.log a + x
    / a := by
  have heq : x = a * (x / a) := by field_simp
  have hmul : Real.log x = Real.log a + Real.log (x / a) := by
    conv_lhs => rw [heq]
    exact Real.log_mul ha.ne' (div_pos hx ha).ne'
  linarith [hmul, Real.log_le_sub_one_of_pos (div_pos hx ha)]
private lemma one_le_two_log_two_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 1 ≤ 2 * Real.log (2 / u)
    / u ^ 2 := by
  have hlog2 : (0.5 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog := Real.log_le_log zero_lt_two ((le_div_iff₀ hu0).mpr (by linarith) : 2 ≤ 2 / u)
  rw [le_div_iff₀ (sq_pos_of_pos hu0)]; nlinarith
private lemma ceil_log_sq_le {c d Δ : ℝ} {p : ℕ} (hc : 0 ≤ c) (hd : 1 ≤ d) (hpow : d / 4 ≤ (2 : ℝ)
    ^ p) (hΔ : Δ ∈ Set.Ioc 0 1) : ((max 1 ⌈c * Real.log (d / Δ ^ 2) / Δ ^ 2⌉₊ : ℕ) : ℝ) ≤ (c * ((p
    : ℝ) + 2) + 2) * Real.log (2 / Δ) / Δ ^ 2 := by
  obtain ⟨hΔ0, hΔ1⟩ := hΔ; let B : ℝ := c * Real.log (d / Δ ^ 2) / Δ ^ 2
  have hp2 : d / Δ ^ 2 ≤ (2 / Δ) ^ (p + 2) := by
    rw [show d / Δ ^ 2 = (d / 4) * (2 / Δ) ^ 2 by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (hpow.trans (pow_le_pow_left₀ zero_le_two ((le_div_iff₀
      hΔ0).mpr (by linarith)) p)) (sq_nonneg _)
  have hlog : Real.log (d / Δ ^ 2) ≤ ((p : ℝ) + 2) * Real.log (2 / Δ) := (Real.log_le_log (by
    positivity) hp2).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg hc (Real.log_nonneg ((one_le_div (sq_pos_of_pos
    hΔ0)).mpr (by nlinarith)))) (sq_nonneg _)
  have hB_le : B ≤ c * ((p : ℝ) + 2) * Real.log (2 / Δ) / Δ ^ 2 := by
    rw [mul_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hc) (sq_nonneg
      Δ)
  have hm : ((max 1 ⌈B⌉₊ : ℕ) : ℝ) ≤ B + 1 := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (Nat.ceil_lt_add_one hB_nn).le
  exact hm.trans ((add_le_add hB_le (one_le_two_log_two_div hΔ0 hΔ1)).trans_eq (by ring))
private lemma mem_payoffHorizonSet {Δ : ℝ} (hΔ : 0 < Δ) : max 1 ⌈432 * Real.log (864 / Δ ^ 2) / Δ ^
    2⌉₊ ∈ {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, √(18 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ Δ / 2} := by
  refine ⟨le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
  have hge : 432 * Real.log (864 / Δ ^ 2) / Δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have h2n3_le : 2 * (n : ℝ) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := by ring_nf; nlinarith [pow_pos hn_pos 3]
  have hlog3 : Real.log (2 * (n : ℝ) ^ 3) ≤ 3 * Real.log (2 * (n : ℝ)) := (Real.log_le_log (by
    positivity) h2n3_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_lin := log_le_log_add_div (x := 2 * (n : ℝ)) (a := 864 / Δ ^ 2) (by positivity) (by
    positivity)
  have hhalf : 216 * (2 * (n : ℝ) / (864 / Δ ^ 2)) = Δ ^ 2 * (n : ℝ) / 2 := by field_simp; ring
  have hlog_part : 216 * Real.log (864 / Δ ^ 2) ≤ Δ ^ 2 * (n : ℝ) / 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hΔ)).mp hge; linarith
  have hdiv : 18 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ) ≤ (Δ / 2) ^ 2 := by
    rw [div_le_iff₀ hn_pos]; nlinarith [hlog3, hlog_lin, hhalf, hlog_part]
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
/-- Nonemptiness and defining property of `payoffConcentrationHorizon Δ` for `0 < Δ`. -/
theorem payoffConcentrationHorizon_spec {Δ : ℝ} (hΔ : 0 < Δ) : {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, √(18 *
    Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ Δ / 2}.Nonempty ∧ 1 ≤ payoffConcentrationHorizon Δ ∧ ∀
    n ≥ payoffConcentrationHorizon Δ, √(18 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ≤ Δ / 2 :=
  have hne := Set.nonempty_of_mem (mem_payoffHorizonSet hΔ)
  ⟨hne, (Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2⟩
/-- Explicit `O(log(2 / Δ) / Δ^2)` upper bound on `payoffConcentrationHorizon Δ` (`Δ ∈ (0, 1]`). -/
theorem payoffConcentrationHorizon_le_of_mem_Ioc {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc 0 1) :
    (payoffConcentrationHorizon Δ : ℝ) ≤ 4322 * Real.log (2 / Δ) / Δ ^ 2 := (Nat.cast_le.mpr
    (Nat.sInf_le (mem_payoffHorizonSet hΔ.1))).trans ((ceil_log_sq_le (p := 8) (by norm_num) (by
    norm_num) (by norm_num) hΔ).trans_eq (by norm_num))
/-- Above `payoffConcentrationHorizon`, average payoff on `E_n ∩ F_n` is `≤ -Δ_θ / 2`. -/
theorem mean_classifierBetPayoff_le_neg_half_gap {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ} {P : Fin
    (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)} (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)}
    (hθ : θ ≠ 0) {n : ℕ} (hn : payoffConcentrationHorizon (confusionNullGap P g θ) ≤ n) {X : ℕ → 𝒳}
    (hX : X ∈ empiricalBandEvent P g θ n ∩ payoffMartingaleEvent P g θ n) : (n : ℝ)⁻¹ * (∑ s ∈
    Finset.range n, classifierBetPayoff g X s) ≤ -confusionNullGap P g θ / 2 := by
  obtain ⟨_, h1, hspec⟩ := payoffConcentrationHorizon_spec (hsep.confusionNullGap_pos hθ)
  linarith [mean_classifierBetPayoff_le_sqrt18_of_mem_events (h1.trans hn) hX, hspec n hn]
private lemma mem_regretHorizonSet {Δ : ℝ} (hΔ : 0 < Δ) : max 1 ⌈128 * Real.log (128 / Δ ^ 2) / Δ ^
    2⌉₊ ∈ {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, 2 * Real.log (n : ℝ) / (n : ℝ) ≤ Δ ^ 2 / 32} := by
  refine ⟨le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
  have hge : 128 * Real.log (128 / Δ ^ 2) / Δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hlog_lin := log_le_log_add_div (x := (n : ℝ)) (a := 128 / Δ ^ 2) hn_pos (by positivity)
  have hhalf : 64 * ((n : ℝ) / (128 / Δ ^ 2)) = Δ ^ 2 * (n : ℝ) / 2 := by field_simp; ring
  have hlog_part : 64 * Real.log (128 / Δ ^ 2) ≤ Δ ^ 2 * (n : ℝ) / 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hΔ)).mp hge; linarith
  rw [div_le_iff₀ hn_pos]; linarith [hlog_lin, hhalf, hlog_part]
/-- Nonemptiness and defining property of `regretHorizon Δ` for `0 < Δ`. -/
theorem regretHorizon_spec {Δ : ℝ} (hΔ : 0 < Δ) : {m : ℕ | 1 ≤ m ∧ ∀ n ≥ m, 2 * Real.log (n : ℝ) /
    (n : ℝ) ≤ Δ ^ 2 / 32}.Nonempty ∧ 1 ≤ regretHorizon Δ ∧ ∀ n ≥ regretHorizon Δ, 2 * Real.log (n :
    ℝ) / (n : ℝ) ≤ Δ ^ 2 / 32 :=
  have hne := Set.nonempty_of_mem (mem_regretHorizonSet hΔ)
  ⟨hne, (Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2⟩
/-- Explicit `O(log(2 / Δ) / Δ^2)` upper bound on `regretHorizon Δ` (`Δ ∈ (0, 1]`). -/
theorem regretHorizon_le_of_mem_Ioc {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc 0 1) : (regretHorizon Δ : ℝ) ≤ 898 *
    Real.log (2 / Δ) / Δ ^ 2 := (Nat.cast_le.mpr (Nat.sInf_le (mem_regretHorizonSet hΔ.1))).trans
    ((ceil_log_sq_le (p := 5) (by norm_num) (by norm_num) (by norm_num) hΔ).trans_eq (by norm_num))
end HorizonBounds

/-! ### Mixture regret bound and log-wealth growth rate -/

section MixtureRegretAndLogWealth
variable {𝒳 : Type*} {L : ℕ}
/-- Mixture log-wealth regret inequality across `lam₀ ∈ [-1 / 2, 0]` for all `1 ≤ n`. -/
theorem log_classifierWealthProcess_ge (g : 𝒳 → Fin (L + 1)) {n : ℕ} (hn : 1 ≤ n) (X : ℕ → 𝒳) {lam₀
    : ℝ} (hlam₀ : lam₀ ∈ Set.Icc (-1 / 2 : ℝ) 0) : (∑ s ∈ Finset.range n, Real.log (1 + lam₀ *
    classifierBetPayoff g X s)) - 2 * Real.log (n : ℝ) ≤ Real.log (classifierWealthProcess g n X)
    := by
  have hfac_pos (s : ℕ) : 0 < 1 + lam₀ * classifierBetPayoff g X s := by
    obtain ⟨h1, h2⟩ := classifierBetPayoff_mem_Icc g X s; nlinarith [hlam₀.1, hlam₀.2]
  have hfb_pos : 0 < fixedBetWealth g lam₀ n X := by
    rw [fixedBetWealth_def, fixedLabelWealth_def]; exact Finset.prod_pos fun s _ ↦ hfac_pos s
  have hlog_fb : Real.log (fixedBetWealth g lam₀ n X) = ∑ s ∈ Finset.range n, Real.log (1 + lam₀ *
    classifierBetPayoff g X s) := by
    rw [fixedBetWealth_def, fixedLabelWealth_def]; exact Real.log_prod fun s _ ↦ (hfac_pos s).ne'
  rcases eq_or_lt_of_le hn with rfl | h2le
  · have hfb1 (lam : ℝ) : fixedBetWealth g lam 1 X = 1 := by
      rw [fixedBetWealth_succ, fixedBetWealth_zero, classifierBetPayoff_zero]; ring
    have hw1 : classifierWealthProcess g 1 X = 1 := by
      rw [classifierWealthProcess_eq_integral]; simp_rw [hfb1]; simp
    simp [hw1, classifierBetPayoff_zero]
  · have hmix := one_div_add_one_mul_fixedBetWealth_le_classifierWealthProcess g n X
      ⟨by linarith [hlam₀.1], hlam₀.2⟩
    have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr h2le
    have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
      nlinarith)
    have hlog_le := Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_right hinv
      hfb_pos.le).trans hmix)
    rw [Real.log_mul (by positivity) hfb_pos.ne', hlog_fb, one_div, Real.log_inv, Real.log_pow]
      at hlog_le
    push_cast at hlog_le; linarith
/-- Quadratic lower bound `x - x ^ 2 ≤ Real.log (1 + x)` for `-1 / 2 ≤ x`. -/
theorem sub_sq_le_log_one_add {x : ℝ} (hx : -1 / 2 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · let φ := (fun y : ℝ ↦ Real.log (1 + id y)) - (id - fun y : ℝ ↦ y ^ 2)
    have hderiv (u : ℝ) (hu : -1 < u) : HasDerivAt φ (u * (1 + 2 * u) / (1 + u)) u :=
      ((((hasDerivAt_id u).const_add (1 : ℝ)).log (by dsimp only [id_eq]; linarith)).sub
        ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u))).congr_deriv (by
          have : 1 + u ≠ 0 := by linarith
          simp only [id_eq]; field_simp; ring)
    have hnn : 0 ≤ φ x := (show φ 0 = 0 by simp [φ]) ▸ antitoneOn_of_deriv_nonpos (convex_Icc (-1 /
      2 : ℝ) 0) (fun u hu ↦ (hderiv u (by linarith [hu.1])).continuousAt.continuousWithinAt) (fun u
      hu ↦ (hderiv u (by linarith [(interior_subset hu).1])).differentiableAt
        |>.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hderiv u (by linarith [hu.1])).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu.2.le (by linarith
          [hu.1])) (by linarith [hu.1]))
      ⟨hx, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    simp only [φ, Pi.sub_apply, id_eq] at hnn; linarith
  · have hid : 2 * x - (x - x ^ 2) * (x + 2) = x ^ 2 * (x + 1) := by ring
    exact ((le_div_iff₀ (by linarith : 0 < x + 2)).mpr (sub_nonneg.mp (hid ▸ mul_nonneg (sq_nonneg
      x) (by linarith)))).trans (Real.le_log_one_add_of_nonneg hx0.le)
/-- Normalized log-wealth lower bound `confusionNullGap ^ 2 / 16 - 2 * log n / n` on `E_n ∩ F_n`.
-/
theorem log_classifierWealthProcess_div_ge_of_mem_events [MeasurableSpace 𝒳] {P : Fin (L + 1) →
    Measure 𝒳} {g : 𝒳 → Fin (L + 1)} (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠
    0) {n : ℕ} (hn : payoffConcentrationHorizon (confusionNullGap P g θ) ≤ n) {X : ℕ → 𝒳} (hX : X ∈
    empiricalBandEvent P g θ n ∩ payoffMartingaleEvent P g θ n) : confusionNullGap P g θ ^ 2 / 16 -
    2 * Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (classifierWealthProcess g n X) / (n : ℝ) := by
  have hΔ_pos := hsep.confusionNullGap_pos hθ
  have hn1 : 1 ≤ n := (payoffConcentrationHorizon_spec hΔ_pos).2.1.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let Ybar : ℝ := (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, classifierBetPayoff g X s
  have hYbar_le := mean_classifierBetPayoff_le_neg_half_gap hsep hθ hn hX
  have hYbar_ge : -1 ≤ Ybar := (le_inv_mul_iff₀ hn_pos).mpr (by
    have h1 : -(n : ℝ) = ∑ _s ∈ Finset.range n, (-1 : ℝ) := by simp
    have h2 := h1.trans_le (Finset.sum_le_sum fun s _ ↦ (classifierBetPayoff_mem_Icc g X s).1)
    linarith)
  let lam₀ : ℝ := Ybar / 2
  have hlam₀ : lam₀ ∈ Set.Icc (-1 / 2 : ℝ) 0 := ⟨by dsimp [lam₀]; linarith,
    by dsimp [lam₀]; linarith⟩
  have hreg := log_classifierWealthProcess_ge g hn1 X hlam₀
  have hsum_quad : (n : ℝ) * (lam₀ * Ybar - lam₀ ^ 2) ≤ ∑ s ∈ Finset.range n, Real.log (1 + lam₀ *
    classifierBetPayoff g X s) := by
    have hpt (s : ℕ) : lam₀ * classifierBetPayoff g X s - lam₀ ^ 2 ≤ Real.log (1 + lam₀ *
      classifierBetPayoff g X s) := by
      obtain ⟨hy1, hy2⟩ := classifierBetPayoff_mem_Icc g X s
      have hsq_le : (lam₀ * classifierBetPayoff g X s) ^ 2 ≤ lam₀ ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (classifierBetPayoff_sq_le_one g X
          s)
      linarith [sub_sq_le_log_one_add (x := lam₀ * classifierBetPayoff g X s) (by nlinarith
        [hlam₀.1, hlam₀.2])]
    refine (le_of_eq ?_).trans (Finset.sum_le_sum fun s _ ↦ hpt s)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]; dsimp [Ybar]; field_simp
  have hquad_gap : confusionNullGap P g θ ^ 2 / 16 ≤ lam₀ * Ybar - lam₀ ^ 2 := by
    rw [show lam₀ * Ybar - lam₀ ^ 2 = Ybar ^ 2 / 4 by dsimp [lam₀]; ring]
    nlinarith [hYbar_le, hΔ_pos]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]; nlinarith [hreg, hsum_quad, hquad_gap]
/-- Above `max (payoffConcentrationHorizon Δ) (regretHorizon Δ)`, normalized log-wealth is `≥
confusionNullGap P g θ ^ 2 / 32` on `E_n ∩ F_n`. -/
theorem log_classifierWealthProcess_div_ge_div32 [MeasurableSpace 𝒳] {P : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) {n : ℕ}
    (hn : max (payoffConcentrationHorizon (confusionNullGap P g θ)) (regretHorizon
    (confusionNullGap P g θ)) ≤ n) {X : ℕ → 𝒳} (hX : X ∈ empiricalBandEvent P g θ n ∩
    payoffMartingaleEvent P g θ n) : confusionNullGap P g θ ^ 2 / 32 ≤ Real.log
    (classifierWealthProcess g n X) / (n : ℝ) := by
  linarith [log_classifierWealthProcess_div_ge_of_mem_events hsep hθ ((le_max_left _ _).trans hn)
    hX, (regretHorizon_spec (hsep.confusionNullGap_pos hθ)).2.2 n ((le_max_right _ _).trans hn)]
end MixtureRegretAndLogWealth

/-! ### Expected stopping time, power-one guarantee, and joint offline-online bridge -/

section StoppingTimeGuarantees
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ} (P : Fin (L + 1) → Measure 𝒳)
  {g : 𝒳 → Fin (L + 1)}
private lemma lintegral_classifierStoppingTime_le_nat_add (hg : Measurable g) (hsep :
    IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    let Δ := confusionNullGap P g θ
    let T : ℕ := max (max (payoffConcentrationHorizon Δ) (regretHorizon Δ))
      ⌈32 * Real.log (1 / α) / Δ ^ 2⌉₊
    ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P θ) ≤
      (T : ℝ≥0∞) + ENNReal.ofReal (((L : ℝ) + 2) * Real.pi ^ 2 / 6) := by
  intro Δ T; let μ := onlineMeasure P θ; let τ := classifierStoppingTime g α
  let tail (k : ℕ) : ℝ≥0∞ := μ {X | (k : WithTop ℕ) < τ X}
  have hΔ_pos : 0 < Δ := hsep.confusionNullGap_pos hθ
  have hT1 : 1 ≤ T := ((payoffConcentrationHorizon_spec hΔ_pos).2.1.trans (le_max_left _ _)).trans
    (le_max_left _ _)
  rw [lintegral_toENNReal_eq_tsum_measure_gt μ (isStoppingTime_classifierStoppingTime hg
    α).measurable']
  have htail_pt (j : ℕ) : tail (T + j) ≤ ENNReal.ofReal (((L : ℝ) + 2) * (1 / ((j + 1 : ℕ) : ℝ) ^
    2)) := by
    let m : ℕ := T + j; have hm_T : T ≤ m := Nat.le_add_right T j
    have hm1 : 1 ≤ m := hT1.trans hm_T; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hsub : {X | (m : WithTop ℕ) < τ X} ⊆
        (empiricalBandEvent P g θ m)ᶜ ∪ (payoffMartingaleEvent P g θ m)ᶜ := fun X hX ↦ by
      have hlt_w := (lt_wealthStoppingTime_iff (classifierWealthProcess g) α X m).mp hX m hm1 le_rfl
      by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      have hlw := log_classifierWealthProcess_div_ge_div32 hsep hθ ((le_max_left _ _).trans hm_T)
        hnot
      have hm_ceil : 32 * Real.log (1 / α) / Δ ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right _ _).trans hm_T))
      have hlog_ge : Real.log (1 / α) ≤ Real.log (classifierWealthProcess g m X) := by
        linarith [(div_le_iff₀ (sq_pos_of_pos hΔ_pos)).mp hm_ceil, (le_div_iff₀ hm_pos).mp hlw]
      exact not_lt_of_ge ((Real.log_le_log_iff (one_div_pos.mpr hα.1) (classifierWealthProcess_pos
        g m X)).mp hlog_ge) hlt_w
    have hjm : 1 / (m : ℝ) ^ 2 ≤ 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := one_div_le_one_div_of_le (by
      positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) 2)
    have hreal_le : μ.real {X | (m : WithTop ℕ) < τ X} ≤ ((L : ℝ) + 2) * (1 / ((j + 1 : ℕ) : ℝ) ^
      2) := ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ((add_le_add
      (measureReal_empiricalBandEvent_compl_le P hg θ hm1)
      (measureReal_payoffMartingaleEvent_compl_le P hg θ hm1)).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hjm (by positivity)))
    dsimp only [tail]; rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hhead_le (N : ℕ) : (∑ k ∈ Finset.range N, tail k) ≤ (N : ℝ≥0∞) := (Finset.sum_le_sum fun _ _
    ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq (by simp)
  have hdom := hasSum_inv_succ_sq.mul_left ((L : ℝ) + 2)
  refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
  rcases le_or_gt M T with hMT | hTM
  · exact ((hhead_le M).trans (Nat.cast_le.mpr hMT)).trans le_self_add
  · change (∑ k ∈ Finset.range M, tail k) ≤ _
    rw [show M = T + (M - T) by omega, Finset.sum_range_add]
    refine add_le_add (hhead_le T) ((Finset.sum_le_sum fun j _ ↦ htail_pt j).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact ENNReal.ofReal_le_ofReal ((hdom.summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
      (hdom.tsum_eq.trans (by ring)))
/-- Finite Lebesgue expectation of `classifierStoppingTime g α` under `onlineMeasure P θ`. -/
theorem lintegral_classifierStoppingTime_ne_top (hg : Measurable g) (hsep : IsSeparableClassifier P
    g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P θ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_classifierStoppingTime_le_nat_add P hg hsep hθ hα)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.ofReal_ne_top⟩
/-- Non-asymptotic expected stopping time bound via `payoffConcentrationHorizon` & `regretHorizon`.
-/
theorem toReal_lintegral_classifierStoppingTime_le_max (hg : Measurable g) (hsep :
    IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P
    θ)).toReal ≤ max (max (payoffConcentrationHorizon (confusionNullGap P g θ) : ℝ) (regretHorizon
    (confusionNullGap P g θ) : ℝ)) (32 * Real.log (1 / α) / confusionNullGap P g θ ^ 2) + 1 + ((L :
    ℝ) + 2) * Real.pi ^ 2 / 6 := by
  let Δ := confusionNullGap P g θ
  let T : ℕ := max (max (payoffConcentrationHorizon Δ) (regretHorizon Δ)) ⌈32 * Real.log (1 / α) /
    Δ ^ 2⌉₊
  let A : ℝ := max (payoffConcentrationHorizon Δ : ℝ) (regretHorizon Δ : ℝ)
  let B : ℝ := 32 * Real.log (1 / α) / Δ ^ 2
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top T,
    ENNReal.ofReal_ne_top⟩) (lintegral_classifierStoppingTime_le_nat_add P hg hsep hθ hα)
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top T) ENNReal.ofReal_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at htr
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0
    : ℝ) ≤ 32) (Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le))) (sq_nonneg Δ))
  have hT_le : (T : ℝ) ≤ max A B + 1 := by
    dsimp [T, A, B] at hceil ⊢; rw [Nat.cast_max, Nat.cast_max]
    exact max_le (by linarith [le_max_left A B]) (by linarith [le_max_right A B, hceil.le])
  linarith
private lemma one_le_two_log_two_div_gap (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ :
    θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : confusionNullGap P g θ ∈
    Set.Ioc 0 1 ∧ Real.log (2 / confusionNullGap P g θ) ≤ Real.log (2 / (α * confusionNullGap P g
    θ)) ∧ 1 ≤ 2 * (Real.log (2 / (α * confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2) := by
  obtain ⟨hα0, hα1⟩ := hα; let Δ := confusionNullGap P g θ
  have hΔ0 : 0 < Δ := hsep.confusionNullGap_pos hθ
  have hΔ1 : Δ ≤ 1 := by
    dsimp only [Δ]; rw [confusionNullGap_def]
    linarith [confusionProb_le_one P g θ θ, confusionProb_nonneg P g θ 0]
  have hlog : Real.log (2 / Δ) ≤ Real.log (2 / (α * Δ)) := Real.log_le_log (by positivity)
    ((div_le_div_iff₀ hΔ0 (mul_pos hα0 hΔ0)).mpr (by nlinarith))
  exact ⟨⟨hΔ0, hΔ1⟩, hlog, (one_le_two_log_two_div hΔ0 hΔ1).trans ((div_le_div_of_nonneg_right (by
    linarith) (sq_nonneg Δ)).trans_eq (mul_div_assoc _ _ _))⟩
/-- Explicit universal-constant bound `≤ 4324 * (Real.log (2 / (α * Δ_θ)) / Δ_θ ^ 2) + ((L : ℝ) +
2) * Real.pi ^ 2 / 6`. -/
theorem toReal_lintegral_classifierStoppingTime_le_log_add (hg : Measurable g) (hsep :
    IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P
    θ)).toReal ≤ 4324 * (Real.log (2 / (α * confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2)
    + ((L : ℝ) + 2) * Real.pi ^ 2 / 6 := by
  obtain ⟨⟨hΔ0, hΔ1⟩, hlog_2Δ, h1_le⟩ := one_le_two_log_two_div_gap P hsep hθ hα
  obtain ⟨hα0, hα1⟩ := hα
  let R : ℝ := Real.log (2 / (α * confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2
  have h1_le' : 1 ≤ 2 * R := h1_le
  have hαΔ_pos : 0 < α * confusionNullGap P g θ := mul_pos hα0 hΔ0
  have hlog_nn : 0 ≤ Real.log (2 / (α * confusionNullGap P g θ)) :=
    Real.log_nonneg ((one_le_div hαΔ_pos).mpr (by nlinarith))
  have hlog_1α : Real.log (1 / α) ≤ Real.log (2 / (α * confusionNullGap P g θ)) :=
    Real.log_le_log (by positivity) ((div_le_div_iff₀ hα0 hαΔ_pos).mpr (by nlinarith))
  have hscale {x : ℝ} (hx : x ≤ 4322 * Real.log (2 / (α * confusionNullGap P g θ))) :
      x / confusionNullGap P g θ ^ 2 ≤ 4322 * R :=
    (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans_eq (mul_div_assoc _ _ _)
  have hp_le := (payoffConcentrationHorizon_le_of_mem_Ioc ⟨hΔ0, hΔ1⟩).trans (hscale (by linarith))
  have hr_le := (regretHorizon_le_of_mem_Ioc ⟨hΔ0, hΔ1⟩).trans (hscale (by linarith))
  have hb_le : 32 * Real.log (1 / α) / confusionNullGap P g θ ^ 2 ≤ 4322 * R :=
    hscale (by linarith)
  have hmax := max_le (max_le hp_le hr_le) hb_le
  have htr := toReal_lintegral_classifierStoppingTime_le_max P hg hsep hθ ⟨hα0, hα1⟩
  change _ ≤ 4324 * R + _
  linarith
/-- Existence of `C > 0` yielding `O(log(2 / (α Δ_θ)) / Δ_θ^2)` on `α ∈ (0, 1)` and `O(log(1 / (α
Δ_θ)) / Δ_θ^2)` on `α ∈ (0, 1 / 2]`. -/
theorem exists_toReal_lintegral_classifierStoppingTime_le (hg : Measurable g) (hsep :
    IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] : ∃ C >
    0, (∀ α ∈ Set.Ioo 0 1, (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P
    θ)).toReal ≤ C * (Real.log (2 / (α * confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2)) ∧
    (∀ α ∈ Set.Ioc 0 (1 / 2), (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure
    P θ)).toReal ≤ C * (Real.log (1 / (α * confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2))
    := by
  let Δ := confusionNullGap P g θ; have hΔ_pos : 0 < Δ := hsep.confusionNullGap_pos hθ
  have hΔ1 : Δ ≤ 1 := by
    dsimp only [Δ]; rw [confusionNullGap_def]
    linarith [confusionProb_le_one P g θ θ, confusionProb_nonneg P g θ 0]
  let K : ℝ := 4324 + 2 * (((L : ℝ) + 2) * Real.pi ^ 2 / 6); have hK_pos : 0 < K := by positivity
  have hpart1 : ∀ α ∈ Set.Ioo 0 1, (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X)
    ∂(onlineMeasure P θ)).toReal ≤
        K * (Real.log (2 / (α * Δ)) / Δ ^ 2) := fun α hα ↦ by
    obtain ⟨_, _, h1_le⟩ := one_le_two_log_two_div_gap P hsep hθ hα
    have hpi := le_mul_of_one_le_right (by positivity : 0 ≤ ((L : ℝ) + 2) * Real.pi ^ 2 / 6) h1_le
    dsimp [K]; linarith [toReal_lintegral_classifierStoppingTime_le_log_add P hg hsep hθ hα]
  refine ⟨2 * K, by positivity, fun α ⟨hα0, hα1⟩ ↦ ?_, fun α ⟨hα0, hαh⟩ ↦ ?_⟩
  · have hnn : 0 ≤ Real.log (2 / (α * Δ)) / Δ ^ 2 := div_nonneg
      (Real.log_nonneg ((one_le_div (mul_pos hα0 hΔ_pos)).mpr (by nlinarith))) (sq_nonneg Δ)
    exact (hpart1 α ⟨hα0, hα1⟩).trans (by nlinarith)
  · have hαΔ_pos : 0 < α * Δ := mul_pos hα0 hΔ_pos
    have hαΔ_le : α * Δ ≤ 1 / 2 := (mul_le_of_le_one_right hα0.le hΔ1).trans hαh
    have h2sq : 2 / (α * Δ) ≤ (1 / (α * Δ)) ^ 2 := by
      rw [one_div_pow, div_le_div_iff₀ hαΔ_pos (sq_pos_of_pos hαΔ_pos)]
      nlinarith [hαΔ_pos, hαΔ_le]
    have hlog : Real.log (2 / (α * Δ)) ≤ 2 * Real.log (1 / (α * Δ)) := (Real.log_le_log (by
      positivity) h2sq).trans_eq (by rw [Real.log_pow]; norm_num)
    exact (hpart1 α ⟨hα0, by linarith⟩).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog (sq_nonneg Δ)) hK_pos.le).trans_eq (by ring))
/-- Power-one guarantee `(onlineMeasure P θ).real {X | classifierStoppingTime g α X < ⊤} = 1`. -/
theorem classifierStoppingTime_alt_eq_one (hg : Measurable g) (hsep : IsSeparableClassifier P g) {θ
    : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (onlineMeasure P θ).real {X | classifierStoppingTime g α X < ⊤} = 1 := by
  have hτ := isStoppingTime_classifierStoppingTime hg α
  have hae : ∀ᵐ X ∂(onlineMeasure P θ), X ∈ {X | classifierStoppingTime g α X < ⊤} :=
    (hτ.ae_ne_top_of_lintegral_toENNReal_ne_top (lintegral_classifierStoppingTime_ne_top P hg hsep
    hθ hα)).mono fun _ h ↦ lt_top_iff_ne_top.mpr h
  have hm : MeasurableSet {X | classifierStoppingTime g α X < ⊤} :=
    hτ.measurable' measurableSet_Iio
  rw [measureReal_def, (mem_ae_iff_prob_eq_one hm).mp hae, ENNReal.toReal_one]
/-- Combined level-`α`, power-one, and expected stopping time theorem under `g`. -/
theorem classifierStoppingTime_levelAlpha_powerOne_and_expected [∀ θ', IsProbabilityMeasure (P θ')]
    (hg : Measurable g) (hsep : IsSeparableClassifier P g) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (onlineMeasure P 0).real {X | classifierStoppingTime g α X < ⊤} ≤ α ∧ (∀ θ : Fin (L + 1), θ ≠ 0
    → (onlineMeasure P θ).real {X | classifierStoppingTime g α X < ⊤} = 1 ∧ ∫⁻ X, ENat.toENNReal
    (classifierStoppingTime g α X) ∂(onlineMeasure P θ) ≠ ⊤ ∧ (∫⁻ X, ENat.toENNReal
    (classifierStoppingTime g α X) ∂(onlineMeasure P θ)).toReal ≤ 4324 * (Real.log (2 / (α *
    confusionNullGap P g θ)) / confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) :=
    ⟨classifierStoppingTime_null_le P hg hsep hα.1, fun θ hθ ↦ ⟨classifierStoppingTime_alt_eq_one
    (θ := θ) P hg hsep hθ hα, lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα,
    toReal_lintegral_classifierStoppingTime_le_log_add P hg hsep hθ hα⟩⟩
/-- `fun ω ↦ classifierStoppingTime (φ ω.1) α ω.2` is a `classifierJointFiltration` stopping time.
-/
theorem isStoppingTime_classifierJointFiltration_classifierStoppingTime {N : ℕ} (φ : (Fin (L + 1) →
    Fin N → 𝒳) → 𝒳 → Fin (L + 1)) (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1
    p.2)) (α : ℝ) : IsStoppingTime (classifierJointFiltration φ hφ) (fun ω ↦ classifierStoppingTime
    (φ ω.1) α ω.2) := by
  let CJ := classifierJointFiltration φ hφ
  have hadp : StronglyAdapted CJ (fun n ω ↦ classifierWealthProcess (φ ω.1) n ω.2) := fun n ↦ by
    let extFin (v : Fin n → Fin (L + 1)) (k : ℕ) := if hk : k < n then v ⟨k, hk⟩ else 0
    let proj (p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) (i : Fin n) := φ p.1 (p.2 i.val)
    have hproj : Measurable[CJ n] proj :=
      (@measurable_pi_iff _ (Fin n) _ (CJ n) _ proj).mpr fun i ↦ by
        rw [classifierJointFiltration_def]
        exact (comap_measurable _).mono (le_sup_of_le_right (le_iSup₂_of_le i.val i.isLt le_rfl))
          le_rfl
    change StronglyMeasurable[CJ n] (fun ω ↦ classifierWealthProcess (φ ω.1) n ω.2)
    rw [show (fun ω : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦
      classifierWealthProcess (φ ω.1) n ω.2) = (fun v ↦ labelWealthProcess n (extFin v)) ∘ proj by
        ext ω; rw [classifierWealthProcess_def]; exact labelWealthProcess_congr fun i hi ↦ by
          simp [extFin, proj, hi]]
    exact (Measurable.of_discrete (f := fun v : Fin n → Fin (L + 1) ↦ labelWealthProcess n (extFin
      v))).stronglyMeasurable
      |>.comp_measurable hproj
  have hfn : wealthStoppingTime (fun n ω ↦ classifierWealthProcess (φ ω.1) n ω.2) α = fun ω : (Fin
    (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ classifierStoppingTime (φ ω.1) α ω.2 := by
    ext ω; simp [classifierStoppingTime_def, wealthStoppingTime_def]
  exact hfn ▸ isStoppingTime_wealthStoppingTime hadp α
/-- Any jointly measurable policy `φ` valued in `𝒢` forms an `IsClassifierSeqTest 𝒢`. -/
theorem isClassifierSeqTest_classifierStoppingTime {N : ℕ} {𝒢 : Set (𝒳 → Fin (L + 1))} {φ : (Fin (L
    + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)} (h𝒢 : ∀ T, φ T ∈ 𝒢) (hφ : Measurable (fun p : (Fin (L + 1)
    → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (α : ℝ) : IsClassifierSeqTest 𝒢 (φ, fun ω ↦
    classifierStoppingTime (φ ω.1) α ω.2) := ⟨h𝒢, hφ,
    isStoppingTime_classifierJointFiltration_classifierStoppingTime φ hφ α⟩
/-- Joint `offlineOnlineMeasure` bridge: any jointly measurable policy `φ` outputting separable
classifiers for `P` yields an `IsLevelAlphaPowerOne` sequential test for `α ∈ (0, 1)`. -/
theorem isLevelAlphaPowerOne_classifierStoppingTime {N : ℕ} [∀ θ', IsProbabilityMeasure (P θ')] {φ
    : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)} (hφ : Measurable (fun p : (Fin (L + 1) → Fin N →
    𝒳) × 𝒳 ↦ φ p.1 p.2)) (hsep : ∀ T, IsSeparableClassifier P (φ T)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    : IsLevelAlphaPowerOne (N := N) P α (fun ω ↦ classifierStoppingTime (φ ω.1) α ω.2) := by
  let τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ := fun ω ↦ classifierStoppingTime (φ
    ω.1) α ω.2
  have hm : MeasurableSet {ω | τ ω < ⊤} :=
    (isStoppingTime_classifierJointFiltration_classifierStoppingTime φ hφ α).measurable'
    measurableSet_Iio
  have hφT (T : Fin (L + 1) → Fin N → 𝒳) : Measurable (φ T) := hφ.comp (measurable_const.prodMk
    measurable_id)
  rw [isLevelAlphaPowerOne_iff]; refine ⟨?_, fun θ hθ ↦ ?_⟩
  · have hprod : offlineOnlineMeasure P N 0 {ω | τ ω < ⊤} ≤ ENNReal.ofReal α := by
      rw [offlineOnlineMeasure_def, Measure.prod_apply hm]
      refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal α) fun T ↦ ?_).trans_eq (by rw
        [lintegral_const, measure_univ, mul_one])
      rw [← ENNReal.ofReal_toReal (measure_ne_top (onlineMeasure P 0) _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (classifierStoppingTime_null_le P (hφT T) (hsep T) hα.1)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq (ENNReal.toReal_ofReal hα.1.le)
  · have hprod : offlineOnlineMeasure P N θ {ω | τ ω < ⊤} = 1 := by
      rw [offlineOnlineMeasure_def, Measure.prod_apply hm]
      simp_rw [show ∀ T, onlineMeasure P θ (Prod.mk T ⁻¹' {ω | τ ω < ⊤}) = 1 from fun T ↦ by
        change onlineMeasure P θ {X | classifierStoppingTime (φ T) α X < ⊤} = 1
        rw [← ENNReal.ofReal_toReal (measure_ne_top (onlineMeasure P θ) _), ← measureReal_def,
          classifierStoppingTime_alt_eq_one P (hφT T) (hsep T) hθ hα, ENNReal.ofReal_one],
        lintegral_const, measure_univ, mul_one]
    rw [measureReal_def, hprod, ENNReal.toReal_one]
end StoppingTimeGuarantees

end Papers.arxiv_2603_20135
