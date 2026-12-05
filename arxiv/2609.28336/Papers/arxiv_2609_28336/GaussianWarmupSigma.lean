module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.GaussianWarmupAdaptive
public import Papers.arxiv_2609_28336.GaussianWarmupKnown
public import Papers.arxiv_2609_28336.SampleStats

import PaperLib.Data.EReal.Scaling
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_28336.ExtremeValues

/-!
# Warm-Up Scale Estimation and Unknown-`σ` Confidence Interval

This module formalizes the warm-up scale bounds and scale-adaptive confidence interval
$\widehat{\mathrm{CI}}^{(2)}_{n,\epsilon,\alpha}$ for unknown $\sigma$ and known $\epsilon$
from Appendix B.3 of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `tPrimeWarmup`, `sigma_ub`: upper quantile-gap concentration (`lemma:sigma-ub`).
- `rWarmup`, `sigmaHatL0`, `sigmaHatR0`, `cor_sigma_CI`: empirical confidence bounds
  $\hat{\sigma}_{\mathrm{L}}^0 \le \sigma \le \hat{\sigma}_{\mathrm{R}}^0$ (`cor:sigma-CI`).
- `ciWarmup2`, `cPrimeWarmup`, `prop_unknown_sigma`: coverage and minimax length rate for unknown
  $\sigma$ and known $\epsilon$ (`prop:unknown-sigma`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

private lemma ereal_add_coe_le_coe_iff (x : EReal) (c r : ℝ) :
    x + (c : EReal) ≤ (r : EReal) ↔ x ≤ ((r - c : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe a =>
    rw [← EReal.coe_add a c, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le.symm
  | top => simp [-EReal.coe_sub]

private lemma ereal_sub_coe_le_coe_iff (x : EReal) (c r : ℝ) :
    x - (c : EReal) ≤ (r : EReal) ↔ x ≤ ((r + c : ℝ) : EReal) := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_add_coe_le_coe_iff, sub_neg_eq_add]

private lemma coe_le_ereal_add_coe_iff (x : EReal) (c r : ℝ) :
    (r : EReal) ≤ x + (c : EReal) ↔ ((r - c : ℝ) : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => simp [-EReal.coe_sub]
  | coe a =>
    rw [← EReal.coe_add a c, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, add_comm a c]
    exact (sub_le_iff_le_add' (a := r) (b := c) (c := a)).symm
  | top => simp


private lemma prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G B : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : Gᶜ ⊆ B) (hB : μ B ≤ ENNReal.ofReal γ) : ENNReal.ofReal (1 - γ) ≤ μ G := by
  have hc : μ Gᶜ ≤ ENNReal.ofReal γ := (measure_mono hsub).trans hB
  rw [prob_compl_eq_one_sub hG] at hc; rw [ENNReal.ofReal_sub 1 hγ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hc).trans_eq (add_comm _ _))

private lemma compl_prob_le_of_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hG_prob : ENNReal.ofReal (1 - γ) ≤ μ G) : μ Gᶜ ≤ ENNReal.ofReal γ := by
  rw [prob_compl_eq_one_sub hG, tsub_le_iff_right]
  calc 1 = ENNReal.ofReal (1 - γ + γ) := by rw [sub_add_cancel, ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ := ENNReal.ofReal_add (by linarith) hγ
    _ ≤ μ G + ENNReal.ofReal γ := add_le_add hG_prob le_rfl
    _ = ENNReal.ofReal γ + μ G := add_comm _ _

private lemma union_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B : Set Ω} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) :
    μ (A ∪ B) ≤ ENNReal.ofReal (a + b) :=
  (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add ha hb).symm)


private abbrev warmupRate (n : ℕ) (ε : ℝ) : ℝ :=
  1 / Real.sqrt n + Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))

private def warmupGoodBound (n : ℕ) (σ β t bound : ℝ) (M : Measure RStar) : Prop :=
  ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (β / 2) ∧
    ∀ z ∉ B, (obsSet z).Nonempty ∧
      (QnMinus z (qWarmup n β t)).toReal - (QnPlus z (qWarmup n β t)).toReal + 2 * σ * t ≤ bound

private lemma mul_max_log_le_cWarmup_sub_one {K β : ℝ} (hK : K ≤ 39999) :
    K * max 1 (Real.log (16 / β)) ≤ cWarmup β - 1 := by
  rw [cWarmup_def]
  nlinarith [le_max_left 1 (Real.log (16 / β)), sq_nonneg (max 1 (Real.log (16 / β)) - 1)]

private lemma real_exp_bounds :
    Real.sqrt (Real.exp 1) ≤ 33 / 20 ∧ Real.exp 2 < 9 ∧ Real.exp 4 < 81 ∧
      (400 : ℝ) < Real.exp 6 := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  refine ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩, ?_, ?_, ?_⟩
  · rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  · rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  · rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (400 : ℝ) < (2718 / 1000) ^ 6).trans (pow_lt_pow_left₀
      ((by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
      (by norm_num) (by norm_num))


private lemma one_lt_log_four_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 < Real.log (4 / β) ∧ Real.log (4 / β) ≤ max 1 (Real.log (16 / β)) := by
  have hl4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  exact ⟨hl4.trans_le (Real.log_le_log (by norm_num) ((le_div_iff₀ hβ0).mpr (by linarith))),
    (Real.log_le_log (by positivity)
      (by gcongr; norm_num : 4 / β ≤ 16 / β)).trans (le_max_right _ _)⟩

private lemma eps_le_log_one_div_one_sub {ε : ℝ} (hlt1 : ε < 1) : ε ≤ Real.log (1 / (1 - ε)) := by
  have hexp : Real.exp ε ≤ 1 / (1 - ε) := (le_div_iff₀ (by linarith)).mpr
    ((mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-ε)] : 1 - ε ≤ Real.exp (-ε))
      (Real.exp_pos ε).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  simpa using Real.log_le_log (Real.exp_pos ε) hexp

private lemma log_one_div_one_sub_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hlt1 : ε < 1) :
    0 ≤ Real.log (1 / (1 - ε)) :=
  hε0.trans (eps_le_log_one_div_one_sub hlt1)

private lemma eps_lt_one_and_mm {n : ℕ} (hn : 1 ≤ n) {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / β) / n) :
    ε < 1 ∧ ε ≤ 1 - Real.log (8 / β) / n ∧ ε ≤ Real.log (1 / (1 - ε)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h8 : (1 : ℝ) < 8 / β := by rw [one_lt_div hβ0]; linarith
  have hle_b : Real.log (8 / β) ≤ Real.logb 2 (8 / β) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_pos h8, Real.log_two_lt_d9]
  have h4pos : 0 < 4 * Real.logb 2 (8 / β) / n := by
    have := (Real.log_pos h8).trans_le hle_b; positivity
  have hlt1 : ε < 1 := by linarith
  have hmm : Real.log (8 / β) / n ≤ 4 * Real.logb 2 (8 / β) / n :=
    div_le_div_of_nonneg_right (by linarith [Real.log_pos h8]) hn_pos.le
  exact ⟨hlt1, by linarith, eps_le_log_one_div_one_sub hlt1⟩


private lemma warmupRate_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 0 ≤ warmupRate n ε :=
  add_nonneg (by positivity) (div_nonneg (log_one_div_one_sub_nonneg hε0 hε1) (Real.sqrt_nonneg _))


/-! ### Section 4: Unknown `σ`, Known `ε` (`lemma:sigma-ub`, `cor:sigma-CI`) -/

private lemma measurable_ereal_toReal : Measurable EReal.toReal := by
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic ℝ]
  refine measurable_generateFrom ?_; rintro _ ⟨r, rfl⟩
  change MeasurableSet {x : EReal | x.toReal ≤ r}
  rcases lt_or_ge r 0 with hr | hr
  · exact (show {x : EReal | x.toReal ≤ r} = Set.Ioc ⊥ (r : EReal) by
      ext x; induction x using EReal.rec <;> simp [hr]) ▸ measurableSet_Ioc
  · exact (show {x : EReal | x.toReal ≤ r} = Set.Iic (r : EReal) ∪ ({⊤} : Set EReal) by
      ext x; induction x using EReal.rec <;> simp [hr]) ▸
      measurableSet_Iic.union (measurableSet_singleton _)

private lemma measurableSet_obsSet_nonempty (n : ℕ) :
    MeasurableSet {z : Fin n → RStar | (obsSet z).Nonempty} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (show {z : Fin 0 → RStar | (obsSet z).Nonempty} = ∅ by
      ext z; simp [Finset.eq_empty_of_isEmpty (obsSet z)]) ▸ MeasurableSet.empty
  · exact (show {z : Fin n → RStar | (obsSet z).Nonempty} = {z : Fin n → RStar | 0 < pHat z} by
      ext z; simp only [Set.mem_ofPred_eq, pHat_def]
      exact ⟨fun h ↦ div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h)) (by positivity),
        fun h ↦ Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left
          ((div_eq_mul_inv ((obsSet z).card : ℝ) n) ▸ h) (by positivity)))⟩) ▸
      measurable_pHat measurableSet_Ioi


/-- Tail cutoff `t'_{n,ε,α} = √(max 1 ((log(n ε²) - log log(12 / α)) / 2))` (`eq:t'-defn`). -/
def tPrimeWarmup (n : ℕ) (ε α : ℝ) : ℝ :=
  Real.sqrt (max 1 ((Real.log (n * ε ^ 2) - Real.log (Real.log (12 / α))) / 2))

lemma tPrimeWarmup_def (n : ℕ) (ε α : ℝ) :
    tPrimeWarmup n ε α =
      Real.sqrt (max 1 ((Real.log (n * ε ^ 2) - Real.log (Real.log (12 / α))) / 2)) := by
  unfold tPrimeWarmup; rfl

private lemma one_le_tPrimeWarmup (n : ℕ) (ε α : ℝ) : 1 ≤ tPrimeWarmup n ε α := by
  rw [tPrimeWarmup_def]; exact Real.one_le_sqrt.mpr (le_max_left _ _)

private lemma tPrimeWarmup_le_sqrt_n {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : tPrimeWarmup n ε α ≤ Real.sqrt n := by
  rw [tPrimeWarmup_def]; refine Real.sqrt_le_sqrt (max_le (by exact_mod_cast hn) ?_)
  have hn_pos : (0 : ℝ) < n := by positivity
  have h12 : 1 < Real.log (12 / α) := by
    rw [show (12 : ℝ) / α = 4 / (α / 3) by ring]
    exact (one_lt_log_four_div (by positivity) (by linarith)).1
  have hlog12 : 0 < Real.log (Real.log (12 / α)) := Real.log_pos h12
  rcases eq_or_lt_of_le (mul_nonneg hn_pos.le (sq_nonneg ε)) with h0 | hpos
  · rw [← h0, Real.log_zero]; linarith
  · have hlog_le : Real.log (n * ε ^ 2) ≤ n :=
      (Real.log_le_log hpos (by nlinarith [sq_le_one_iff₀ hε0 |>.mpr hε1.le] :
        n * ε ^ 2 ≤ n)).trans (by linarith [Real.log_le_sub_one_of_pos hn_pos])
    linarith

private lemma sigma_ub_event {n : ℕ} (hn : 1 ≤ n) {θ σ α ε : ℝ} (hσ : 0 < σ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
    (hn_large : cWarmup (α / 3) ≤ n) {M : Measure RStar}
    (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    warmupGoodBound n σ (α / 3) (tPrimeWarmup n ε α)
      (2 * cWarmup (α / 3) * σ * warmupRate n ε) M := by
  have hβ0 : 0 < α / 3 := by positivity
  have hβ1 : α / 3 ≤ 1 := by linarith
  have hε1' : ε ≤ 1 - 4 * Real.logb 2 (8 / (α / 3)) / n := by
    simpa [show (8 : ℝ) / (α / 3) = 24 / α by ring] using hε1
  obtain ⟨hε_lt1, _, _⟩ := eps_lt_one_and_mm hn hβ0 hβ1 hε1'
  let A := Real.log (4 / (α / 3))
  have hA_eq : Real.log (12 / α) = A := by dsimp [A]; congr 1; ring
  obtain ⟨hA_gt1, _⟩ := one_lt_log_four_div hβ0 hβ1
  have hrate_nn := warmupRate_nonneg (n := n) hε0 hε_lt1
  have hc_ge : 1 ≤ cWarmup (α / 3) := one_le_cWarmup (α / 3)
  rcases le_or_gt (n * ε ^ 2) (Real.exp 2 * A) with hne_le | hne_gt
  · have ht_eq : tPrimeWarmup n ε α = 1 := by
      rw [tPrimeWarmup_def, hA_eq]
      have hle : (Real.log (n * ε ^ 2) - Real.log A) / 2 ≤ 1 := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)) with h0 | hpos
        · have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
          rw [← h0, Real.log_zero]; linarith
        · have hlog := Real.log_le_log hpos hne_le
          rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp] at hlog; linarith
      rw [max_eq_left hle, Real.sqrt_one]
    rw [ht_eq]
    obtain ⟨B, hB_prob, hB_good⟩ := warmup_small_ne_ub hn hσ hβ0 hβ1 hε0 hε_lt1 zero_le_one le_rfl
      (Real.one_le_exp zero_le_two) hne_le real_exp_bounds.2.1.le hn_large hM
    exact ⟨B, hB_prob, fun z hz ↦ ⟨(hB_good z hz).1, (hB_good z hz).2.trans
      (by nlinarith [mul_nonneg hσ.le hrate_nn])⟩⟩
  · have hA_lt_ne : A < n * ε ^ 2 :=
      (lt_mul_of_one_lt_left (by positivity) (Real.one_lt_exp_iff.mpr zero_lt_two)).trans hne_gt
    have ht_eq : tPrimeWarmup n ε α = tWarmup n ε (α / 3) := by
      rw [tPrimeWarmup_def, tWarmup_def, hA_eq]
      have hlog := Real.log_lt_log (by positivity) hne_gt
      rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp] at hlog
      have hgt1 : 1 < (Real.log (n * ε ^ 2) - Real.log A) / 2 := by linarith
      rw [max_eq_right hgt1.le, max_eq_right (zero_le_one.trans hgt1.le)]
    obtain ⟨B, hB_prob, hB_good⟩ :=
      warmup_cases234_ub hn hσ hβ0 hβ1 hε0 hε1' hn_large hA_lt_ne hM
    exact ⟨B, hB_prob, fun z hz ↦ ⟨(hB_good z hz).1, by
      rw [ht_eq]; exact (hB_good z hz).2.trans (by nlinarith [mul_nonneg hσ.le hrate_nn])⟩⟩

/-- Lemma `lemma:sigma-ub` (`main.tex:1123`). -/
theorem sigma_ub :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 6) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
              QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) +
              ((2 * σ * tPrimeWarmup n ε α : ℝ) : EReal) ≤
            ((2 * cWarmup (α / 3) * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε)) /
                  Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) : ℝ) : EReal)} := by
  refine ⟨9000000, by norm_num, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  have hn_large : cWarmup (α / 3) ≤ n := cWarmup_le_of_div_le hn (by positivity) (by linarith)
    (by linarith [show 3000000 / (n : ℝ) = (9000000 / n) / 3 by ring])
  obtain ⟨B, hB_prob, hB_good⟩ := sigma_ub_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
  let p := qWarmup n (α / 3) (tPrimeWarmup n ε α); let t' := tPrimeWarmup n ε α
  let bnd : ℝ := 2 * cWarmup (α / 3) * σ * warmupRate n ε
  have hG_meas : MeasurableSet {z : Fin n → RStar |
      QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ≤ (bnd : EReal)} := by
    have heq : {z : Fin n → RStar |
          QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ≤ (bnd : EReal)} =
        {z | (obsSet z).Nonempty} ∩
          {z | (QnMinus z p).toReal - (QnPlus z p).toReal + 2 * σ * t' ≤ bnd} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      by_cases hobs : (obsSet z).Nonempty
      · obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) t')
        refine ⟨fun h ↦ ⟨hobs, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
        · rw [hqm, hqp, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; exact h
        · rw [hqm, hqp, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact h
      · obtain ⟨h1, h2⟩ := Qn_eq_top_bot_of_not_nonempty hobs (zero_lt_qWarmup n (α / 3) t')
        have htop : QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) = ⊤ := by
          change QnMinus z (qWarmup n (α / 3) t') -
            QnPlus z (qWarmup n (α / 3) t') + ((2 * σ * t' : ℝ) : EReal) = ⊤
          rw [h1, h2]; simp [-EReal.coe_mul]
        rw [htop]; simp [hobs]
    rw [heq]
    have hm : Measurable fun z : Fin n → RStar ↦
        (QnMinus z p).toReal - (QnPlus z p).toReal + 2 * σ * t' :=
      ((measurable_ereal_toReal.comp (measurable_QnMinus (zero_lt_qWarmup n (α / 3) t'))).sub
        (measurable_ereal_toReal.comp
          (measurable_QnPlus (zero_lt_qWarmup n (α / 3) t').le))).add_const _
    exact (measurableSet_obsSet_nonempty n).inter (hm measurableSet_Iic)
  refine prob_ge_one_sub_of_compl_le _ hG_meas (by positivity) (fun z hz ↦ ?_)
    (hB_prob.trans_eq (by ring_nf))
  by_contra hnotB; obtain ⟨hobs, hle⟩ := hB_good z hnotB
  obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) t')
  apply hz; change QnMinus z p - QnPlus z p + ((2 * σ * t' : ℝ) : EReal) ≤ (bnd : EReal)
  rw [hqm, hqp, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hle

/-- Relative width bound `r_{n,ε,α}` in `cor:sigma-CI` (`main.tex:1149`). -/
def rWarmup (n : ℕ) (ε α : ℝ) : ℝ :=
  (cWarmup (α / 3) / tPrimeWarmup n ε α) *
    (1 / Real.sqrt n + Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2))))

lemma rWarmup_def (n : ℕ) (ε α : ℝ) :
    rWarmup n ε α = (cWarmup (α / 3) / tPrimeWarmup n ε α) *
      (1 / Real.sqrt n + Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) := by
  unfold rWarmup; rfl

/-- Lower confidence bound $\hat{\sigma}_{\mathrm{L}}^0$ (`eq:sigma-hat`, `main.tex:1141`). -/
def sigmaHatL0 (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) : EReal :=
  (QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
    QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))) / ((2 * tPrimeWarmup n ε α : ℝ) : EReal)

lemma sigmaHatL0_def (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) :
    sigmaHatL0 n ε α z =
      (QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
        QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))) /
        ((2 * tPrimeWarmup n ε α : ℝ) : EReal) := by
  unfold sigmaHatL0; rfl

/-- Upper confidence bound $\hat{\sigma}_{\mathrm{R}}^0$ (`main.tex:1153`). -/
def sigmaHatR0 (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) : EReal :=
  if 1 - rWarmup n ε α ≤ 0 then ⊤ else sigmaHatL0 n ε α z / ((1 - rWarmup n ε α : ℝ) : EReal)

lemma sigmaHatR0_def (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) :
    sigmaHatR0 n ε α z =
      if 1 - rWarmup n ε α ≤ 0 then ⊤
      else sigmaHatL0 n ε α z / ((1 - rWarmup n ε α : ℝ) : EReal) := by
  unfold sigmaHatR0; rfl

private lemma measurable_sigmaHatL0 (n : ℕ) (ε α : ℝ) : Measurable (sigmaHatL0 n ε α) := by
  let p := qWarmup n (α / 3) (tPrimeWarmup n ε α); let d := 2 * tPrimeWarmup n ε α
  have hd_pos : 0 < d := by linarith [one_le_tPrimeWarmup n ε α]
  have heq : sigmaHatL0 n ε α = Set.piecewise {z : Fin n → RStar | (obsSet z).Nonempty}
      (fun z ↦ (((QnPlus z p).toReal - (QnMinus z p).toReal) / d : EReal)) (fun _ ↦ ⊥) := by
    ext z; rw [sigmaHatL0_def]
    by_cases hobs : (obsSet z).Nonempty
    · obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
      rw [Set.piecewise_eq_of_mem _ _ _ hobs, hqm, hqp, ← EReal.coe_sub, ← EReal.coe_div]; rfl
    · obtain ⟨h1, h2⟩ := Qn_eq_top_bot_of_not_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
      rw [Set.piecewise_eq_of_notMem _ _ _ hobs, h1, h2, EReal.bot_sub]
      exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hd_pos) (EReal.coe_ne_top d)
  rw [heq]
  have hp_meas : Measurable fun z : Fin n → RStar ↦
      ((QnPlus z p).toReal - (QnMinus z p).toReal) / d :=
    ((measurable_ereal_toReal.comp (measurable_QnPlus (zero_lt_qWarmup n (α / 3) _).le)).sub
      (measurable_ereal_toReal.comp (measurable_QnMinus (zero_lt_qWarmup n (α / 3) _)))).div_const d
  exact Measurable.piecewise (measurableSet_obsSet_nonempty n)
    (continuous_coe_real_ereal.measurable.comp hp_meas) measurable_const

private lemma measurable_sigmaHatR0 (n : ℕ) (ε α : ℝ) : Measurable (sigmaHatR0 n ε α) := by
  have heq : sigmaHatR0 n ε α = fun z ↦ if 1 - rWarmup n ε α ≤ 0 then ⊤
      else sigmaHatL0 n ε α z / ((1 - rWarmup n ε α : ℝ) : EReal) :=
    funext (sigmaHatR0_def n ε α)
  rw [heq]; split_ifs with hr
  · exact measurable_const
  · exact (EReal.divRightCoeOrderIso (1 - rWarmup n ε α) (not_le.mp hr)).continuous.measurable.comp
      (measurable_sigmaHatL0 n ε α)

private lemma cor_sigma_CI_event {n : ℕ} (hn : 1 ≤ n) {θ σ α ε : ℝ} (hσ : 0 < σ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
    (hn_large : cWarmup (α / 3) ≤ n) {M : Measure RStar}
    (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ∃ B : Set (Fin n → RStar), (Measure.pi fun _ : Fin n ↦ M) B ≤ ENNReal.ofReal (α / 2) ∧
      ∀ z ∉ B, (obsSet z).Nonempty ∧
        0 ≤ (σ - (sigmaHatL0 n ε α z).toReal) / σ ∧
        (σ - (sigmaHatL0 n ε α z).toReal) / σ ≤ rWarmup n ε α ∧
        sigmaHatL0 n ε α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR0 n ε α z := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ := Measure.pi fun _ : Fin n ↦ M; let t' := tPrimeWarmup n ε α
  have ht'_pos : 0 < t' := lt_of_lt_of_le zero_lt_one (one_le_tPrimeWarmup n ε α)
  obtain ⟨B₁, hB1_prob, hB1_good⟩ := sigma_ub_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
  have hε1' : ε ≤ 1 - 4 * Real.logb 2 (8 / (α / 3)) / n := by
    simpa [show (8 : ℝ) / (α / 3) = 24 / α by ring] using hε1
  have hcov := prop_all_param_known_a hn hσ (by positivity : 0 < α / 3) (by linarith) hε0 hε1' hM
  let G₂ : Set (Fin n → RStar) := {z | θ ∈ (ciWarmup n σ (α / 3) t').set z}
  have hB2_prob : μ G₂ᶜ ≤ ENNReal.ofReal (α / 3) :=
    compl_prob_le_of_ge_one_sub μ ((ciWarmup n σ (α / 3) t').measurableSet_mem θ)
      (by positivity) (by linarith) (hcov.trans (measure_mono fun z hz ↦ hz t' (by positivity)))
  refine ⟨B₁ ∪ G₂ᶜ, (union_prob_le μ (by positivity) (by positivity) hB1_prob hB2_prob).trans_eq
    (by ring_nf), fun z hz ↦ ?_⟩
  rw [Set.mem_union, not_or] at hz; obtain ⟨hobs, h_ub⟩ := hB1_good z hz.1
  have hmem : θ ∈ (ciWarmup n σ (α / 3) t').set z := by by_contra hnot; exact hz.2 hnot
  rw [ConfidenceInterval.mem_set_iff, ciWarmup_lower, ciWarmup_upper] at hmem
  obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) t')
  rw [hqm, hqp, ereal_sub_coe_le_coe_iff, coe_le_ereal_add_coe_iff, EReal.coe_le_coe_iff,
    EReal.coe_le_coe_iff] at hmem
  have hL_eq : sigmaHatL0 n ε α z =
      ((((QnPlus z (qWarmup n (α / 3) t')).toReal -
          (QnMinus z (qWarmup n (α / 3) t')).toReal) / (2 * t') : ℝ) : EReal) := by
    rw [sigmaHatL0_def, hqm, hqp, ← EReal.coe_sub, ← EReal.coe_div]; rfl
  have hL_toReal : (sigmaHatL0 n ε α z).toReal =
      ((QnPlus z (qWarmup n (α / 3) t')).toReal -
        (QnMinus z (qWarmup n (α / 3) t')).toReal) / (2 * t') := by rw [hL_eq, EReal.toReal_coe]
  have hrel_nn : 0 ≤ (σ - (sigmaHatL0 n ε α z).toReal) / σ := by
    rw [hL_toReal]
    exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))) hσ.le
  have hrel_le : (σ - (sigmaHatL0 n ε α z).toReal) / σ ≤ rWarmup n ε α := by
    rw [hL_toReal, rWarmup_def,
      show (σ - ((QnPlus z (qWarmup n (α / 3) t')).toReal -
        (QnMinus z (qWarmup n (α / 3) t')).toReal) / (2 * t')) / σ =
        ((QnMinus z (qWarmup n (α / 3) t')).toReal -
          (QnPlus z (qWarmup n (α / 3) t')).toReal + 2 * σ * t') / (2 * σ * t') by
        field_simp [hσ.ne', ht'_pos.ne']; ring, div_le_iff₀ (by positivity)]
    refine h_ub.trans_eq ?_; dsimp [warmupRate]
    rw [show (tPrimeWarmup n ε α) = t' from rfl]; field_simp [ht'_pos.ne']
  have hL_le_σ : sigmaHatL0 n ε α z ≤ (σ : EReal) := by
    rw [hL_eq, EReal.coe_le_coe_iff]; rw [hL_toReal, div_nonneg_iff] at hrel_nn
    rcases hrel_nn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hσ_le_R : (σ : EReal) ≤ sigmaHatR0 n ε α z := by
    rw [sigmaHatR0_def]; split_ifs with hr
    · exact le_top
    · have hr_pos : 0 < 1 - rWarmup n ε α := not_le.mp hr
      rw [hL_eq, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hr_pos]
      rw [div_le_iff₀ hσ] at hrel_le; rw [hL_toReal] at hrel_le; linarith
  exact ⟨hobs, hrel_nn, hrel_le, hL_le_σ, hσ_le_R⟩

/-- Corollary `cor:sigma-CI` (`main.tex:1146`). -/
theorem cor_sigma_CI :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α / 2) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (obsSet z).Nonempty ∧
            0 ≤ (σ - (sigmaHatL0 n ε α z).toReal) / σ ∧
            (σ - (sigmaHatL0 n ε α z).toReal) / σ ≤ rWarmup n ε α ∧
            sigmaHatL0 n ε α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR0 n ε α z} := by
  refine ⟨9000000, by norm_num, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
  have hn_large : cWarmup (α / 3) ≤ n := cWarmup_le_of_div_le hn (by positivity) (by linarith)
    (by linarith [show 3000000 / (n : ℝ) = (9000000 / n) / 3 by ring])
  obtain ⟨B, hB_prob, hB_good⟩ := cor_sigma_CI_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
  have hm1 : Measurable fun z : Fin n → RStar ↦ (σ - (sigmaHatL0 n ε α z).toReal) / σ :=
    (measurable_const.sub (measurable_ereal_toReal.comp (measurable_sigmaHatL0 n ε α))).div_const σ
  have hG_meas : MeasurableSet
      {z : Fin n → RStar | (obsSet z).Nonempty ∧ 0 ≤ (σ - (sigmaHatL0 n ε α z).toReal) / σ ∧
        (σ - (sigmaHatL0 n ε α z).toReal) / σ ≤ rWarmup n ε α ∧
        sigmaHatL0 n ε α z ≤ (σ : EReal) ∧ (σ : EReal) ≤ sigmaHatR0 n ε α z} :=
    (measurableSet_obsSet_nonempty n).inter ((hm1 measurableSet_Ici).inter
      ((hm1 measurableSet_Iic).inter (((measurable_sigmaHatL0 n ε α) measurableSet_Iic).inter
        ((measurable_sigmaHatR0 n ε α) measurableSet_Ici))))
  refine prob_ge_one_sub_of_compl_le _ hG_meas (by positivity) (fun z hz ↦ ?_) hB_prob
  by_contra hnotB; exact hz (hB_good z hnotB)

private def sigmaHatR0Real (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) : ℝ :=
  ((QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal -
    (QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal) /
    (2 * tPrimeWarmup n ε α * (1 - rWarmup n ε α))

private lemma measurable_sigmaHatR0Real (n : ℕ) (ε α : ℝ) : Measurable (sigmaHatR0Real n ε α) :=
  ((measurable_ereal_toReal.comp (measurable_QnPlus (zero_lt_qWarmup n (α / 3) _).le)).sub
    (measurable_ereal_toReal.comp (measurable_QnMinus (zero_lt_qWarmup n (α / 3) _)))).div_const _

private lemma sigmaHatR0_eq_coe_of_nonempty {n : ℕ} {ε α : ℝ} (hr : rWarmup n ε α ≤ 9 / 10)
    {z : Fin n → RStar} (hobs : (obsSet z).Nonempty) :
    sigmaHatR0 n ε α z = (sigmaHatR0Real n ε α z : EReal) := by
  have hr_pos : 0 < 1 - rWarmup n ε α := by linarith
  obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
  rw [sigmaHatR0_def, ite_eq_right (not_le.mpr hr_pos), sigmaHatL0_def,
    hqm, hqp, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_div, div_div]; rfl

/-- Scale-adaptive confidence interval $\widehat{\mathrm{CI}}^{(2)}_{n,\epsilon,\alpha}$
(`main.tex:1161`). -/
def ciWarmup2 (n : ℕ) (ε α : ℝ) : ConfidenceInterval n where
  lower z := if rWarmup n ε α ≤ 9 / 10 then
      if (obsSet z).Nonempty then
        QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
          sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal)
      else ⊥
    else Zmin z
  upper z := if rWarmup n ε α ≤ 9 / 10 then
      if (obsSet z).Nonempty then
        QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) +
          sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal)
      else ⊤
    else Zmax z
  measurable_lower := by
    split_ifs with hr
    · have heq : (fun z ↦ if (obsSet z).Nonempty then
            QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
              sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal) else ⊥) =
          Set.piecewise {z | (obsSet z).Nonempty} (fun z ↦
            (((QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal -
              sigmaHatR0Real n ε α z * tPrimeWarmup n ε α : ℝ) : EReal)) (fun _ ↦ ⊥) := by
        ext z; by_cases hobs : (obsSet z).Nonempty
        · obtain ⟨_, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
          rw [ite_eq_left hobs, Set.piecewise_eq_of_mem _ _ _ hobs]
          rw [sigmaHatR0_eq_coe_of_nonempty hr hobs]
          conv_lhs => rw [hqp]
          rw [← EReal.coe_mul, ← EReal.coe_sub]
        · rw [ite_eq_right hobs, Set.piecewise_eq_of_notMem _ _ _ hobs]
      rw [heq]
      exact Measurable.piecewise (measurableSet_obsSet_nonempty n)
        (continuous_coe_real_ereal.measurable.comp
          ((measurable_ereal_toReal.comp (measurable_QnPlus (zero_lt_qWarmup n (α / 3) _).le)).sub
            ((measurable_sigmaHatR0Real n ε α).mul_const _))) measurable_const
    · exact measurable_Zmin
  measurable_upper := by
    split_ifs with hr
    · have heq : (fun z ↦ if (obsSet z).Nonempty then
            QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) +
              sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal) else ⊤) =
          Set.piecewise {z | (obsSet z).Nonempty} (fun z ↦
            (((QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal +
              sigmaHatR0Real n ε α z * tPrimeWarmup n ε α : ℝ) : EReal)) (fun _ ↦ ⊤) := by
        ext z; by_cases hobs : (obsSet z).Nonempty
        · obtain ⟨hqm, _⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
          rw [ite_eq_left hobs, Set.piecewise_eq_of_mem _ _ _ hobs]
          rw [sigmaHatR0_eq_coe_of_nonempty hr hobs]
          conv_lhs => rw [hqm]
          rw [← EReal.coe_mul, ← EReal.coe_add]
        · rw [ite_eq_right hobs, Set.piecewise_eq_of_notMem _ _ _ hobs]
      rw [heq]
      exact Measurable.piecewise (measurableSet_obsSet_nonempty n)
        (continuous_coe_real_ereal.measurable.comp
          ((measurable_ereal_toReal.comp (measurable_QnMinus (zero_lt_qWarmup n (α / 3) _))).add
            ((measurable_sigmaHatR0Real n ε α).mul_const _))) measurable_const
    · exact measurable_Zmax

@[simp] lemma ciWarmup2_lower (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) :
    (ciWarmup2 n ε α).lower z = if rWarmup n ε α ≤ 9 / 10 then
        if (obsSet z).Nonempty then
          QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
            sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal)
        else ⊥
      else Zmin z := by
  unfold ciWarmup2; rfl

@[simp] lemma ciWarmup2_upper (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) :
    (ciWarmup2 n ε α).upper z = if rWarmup n ε α ≤ 9 / 10 then
        if (obsSet z).Nonempty then
          QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) +
            sigmaHatR0 n ε α z * ((tPrimeWarmup n ε α : ℝ) : EReal)
        else ⊤
      else Zmax z := by
  unfold ciWarmup2; rfl

lemma ciWarmup2_def (n : ℕ) (ε α : ℝ) (z : Fin n → RStar) :
    (ciWarmup2 n ε α).set z =
      intervalSet ((ciWarmup2 n ε α).lower z) ((ciWarmup2 n ε α).upper z) :=
  ConfidenceInterval.set_def _ _

/-- Explicit rate factor $C_\alpha' > 0$ in `prop:unknown-sigma` (`main.tex:1177`). -/
def cPrimeWarmup (α : ℝ) : ℝ :=
  64 * cWarmup (α / 3) * Real.exp ((16 * cWarmup (α / 3)) ^ 2)

lemma cPrimeWarmup_def (α : ℝ) :
    cPrimeWarmup α = 64 * cWarmup (α / 3) * Real.exp ((16 * cWarmup (α / 3)) ^ 2) := by
  unfold cPrimeWarmup; rfl

lemma cPrimeWarmup_pos (α : ℝ) : 0 < cPrimeWarmup α := by
  rw [cPrimeWarmup_def]; have := one_le_cWarmup (α / 3); positivity

private lemma cWarmup_le_of_rWarmup_le {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε_lt1 : ε < 1) (hr : rWarmup n ε α ≤ 9 / 10) : cWarmup (α / 3) ≤ n := by
  have ht_le := tPrimeWarmup_le_sqrt_n hn hα0 hα1 hε0 hε_lt1
  have ht_pos : 0 < tPrimeWarmup n ε α := lt_of_lt_of_le zero_lt_one (one_le_tPrimeWarmup n ε α)
  have hlog_nn := div_nonneg (log_one_div_one_sub_nonneg hε0 hε_lt1)
    (Real.sqrt_nonneg (max 1 (Real.log (n * ε ^ 2))))
  have hc_nn : 0 ≤ cWarmup (α / 3) := (zero_lt_one.trans_le (one_le_cWarmup (α / 3))).le
  have hstep : cWarmup (α / 3) / (n : ℝ) ≤ rWarmup n ε α := by
    rw [rWarmup_def]
    calc cWarmup (α / 3) / (n : ℝ) = (cWarmup (α / 3) / Real.sqrt n) * (1 / Real.sqrt n) := by
          rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]
      _ ≤ (cWarmup (α / 3) / tPrimeWarmup n ε α) * (1 / Real.sqrt n) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hlog_nn
  exact (div_le_one (by positivity : (0 : ℝ) < n)).mp (hstep.trans (hr.trans (by norm_num)))

private lemma thirtytwo_cWarmup_le_cPrimeWarmup (α : ℝ) :
    32 * cWarmup (α / 3) ≤ cPrimeWarmup α := by
  rw [cPrimeWarmup_def]
  have h1 : 1 ≤ Real.exp ((16 * cWarmup (α / 3)) ^ 2) :=
    Real.one_le_exp (sq_nonneg _)
  have h2 : 0 ≤ cWarmup (α / 3) := (zero_lt_one.trans_le (one_le_cWarmup (α / 3))).le
  nlinarith

private lemma prop_unknown_sigma_large_r_arith {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 ≤ ε) (hε_lt1 : ε < 1) (hαC : 9000000 / (n : ℝ) ≤ α)
    (hr : 9 / 10 < rWarmup n ε α) :
    2 * Real.sqrt (2 * Real.log (4 * n / α)) ≤ cPrimeWarmup α * warmupRate n ε := by
  let K := cWarmup (α / 3); have hK1 : 1 ≤ K := one_le_cWarmup (α / 3)
  have hn_pos : (0 : ℝ) < n := by positivity
  have h4α_le : 4 / α ≤ n := by
    rw [div_le_iff₀ hα0]; have := (div_le_iff₀ hn_pos).mp hαC; linarith
  have hn_ge2 : (2 : ℝ) ≤ n := le_trans ((by norm_num : (2 : ℝ) ≤ 4 / 1).trans (by gcongr)) h4α_le
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have h2log_le : 2 * Real.log (4 * n / α) ≤ 4 * Real.log n := by
    have hlog := Real.log_le_log (by positivity) (by
      rw [show 4 * (n : ℝ) / α = (4 / α) * n by ring, sq]
      exact mul_le_mul_of_nonneg_right h4α_le hn_pos.le : 4 * (n : ℝ) / α ≤ n ^ 2)
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hlog1e_nn := div_nonneg (log_one_div_one_sub_nonneg hε0 hε_lt1)
    (Real.sqrt_nonneg (max 1 (Real.log (n * ε ^ 2))))
  rcases le_or_gt (n : ℝ) (Real.exp ((16 * K) ^ 2)) with hn_small | hn_big
  · have hlog_le : Real.log n ≤ (16 * K) ^ 2 := by
      simpa using Real.log_le_log (by positivity) hn_small
    have h4rad : 2 * Real.sqrt (2 * Real.log (4 * n / α)) ≤ 64 * K := by
      calc 2 * Real.sqrt (2 * Real.log (4 * n / α)) ≤ 2 * Real.sqrt (4 * (16 * K) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
        _ = 64 * K := by
            rw [show 4 * (16 * K) ^ 2 = (32 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
    have hsqrt_le : Real.sqrt n ≤ Real.exp ((16 * K) ^ 2) :=
      (Real.sqrt_le_sqrt hn_small).trans (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by
        nlinarith [Real.one_le_exp (sq_nonneg (16 * K))]⟩)
    have h1_le : 1 ≤ Real.exp ((16 * K) ^ 2) * (1 / Real.sqrt n) := by
      rw [mul_one_div, one_le_div (Real.sqrt_pos.mpr hn_pos)]; exact hsqrt_le
    calc 2 * Real.sqrt (2 * Real.log (4 * n / α)) ≤ 64 * K * 1 := by linarith
      _ ≤ (64 * K) * (Real.exp ((16 * K) ^ 2) * (1 / Real.sqrt n)) := by gcongr
      _ = cPrimeWarmup α * (1 / Real.sqrt n) := by rw [cPrimeWarmup_def]; ring
      _ ≤ cPrimeWarmup α * warmupRate n ε :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlog1e_nn) (cPrimeWarmup_pos α).le
  · have hlogn_big : (16 * K) ^ 2 < Real.log n := by
      have := Real.log_lt_log (Real.exp_pos _) hn_big; rwa [Real.log_exp] at this
    have hsqn_lt : Real.sqrt n < n * ε ^ 2 := by
      by_contra hle; push Not at hle
      have hε_le : ε ≤ n ^ (-(1 / 4 : ℝ)) := by
        have he4 : ε ^ 4 ≤ (n : ℝ)⁻¹ := by
          have h1 : (ε ^ 2) ^ 2 ≤ (Real.sqrt n / n) ^ 2 := by
            rw [mul_comm (n : ℝ)] at hle
            exact pow_le_pow_left₀ (sq_nonneg ε) ((le_div_iff₀ hn_pos).mpr (by linarith)) 2
          rw [div_pow, Real.sq_sqrt hn_pos.le] at h1
          have hdiv : (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
          rw [hdiv] at h1; exact (show ε ^ 4 = (ε ^ 2) ^ 2 by ring).symm ▸ h1
        have he_rpow : ε ^ (4 : ℝ) ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le, show -(1 / 4 : ℝ) * 4 = -1 by norm_num, Real.rpow_neg_one]
          exact_mod_cast he4
        exact (Real.rpow_le_rpow_iff hε0 (by positivity) (by norm_num : (0 : ℝ) < 4)).mp he_rpow
      have hexp4 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-(16 * K) ^ 2 / 4) := by
        rw [← Real.exp_log hn_pos, ← Real.exp_mul, Real.exp_le_exp]; linarith
      have h12_exp : Real.exp (-(16 * K) ^ 2 / 4) ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by nlinarith : -(16 * K) ^ 2 / 4 ≤ -4)).trans (by
          have : (2 : ℝ) < Real.exp 4 := by
            rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            exact (by norm_num : (2 : ℝ) < 2.7182818283 ^ 4).trans (pow_lt_pow_left₀
              Real.exp_one_gt_d9 (by norm_num) (by norm_num))
          rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
      have hε_half : ε ≤ 1 / 2 := hε_le.trans (hexp4.trans h12_exp)
      have hlog1e : Real.log (1 / (1 - ε)) ≤ 2 * ε := by
        have hle1 : 1 / (1 - ε) ≤ 1 + 2 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
        exact (Real.log_le_log (by positivity) hle1).trans
          (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * ε)])
      have hn_4 : 1 / Real.sqrt n ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le,
          Real.rpow_neg hn_pos.le, inv_le_inv₀ (by positivity) (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hKexp : K * Real.exp (-(16 * K) ^ 2 / 4) ≤ 3 / 10 := by
        have hexp_ge := Real.add_one_le_exp ((16 * K) ^ 2 / 4)
        rw [show -(16 * K) ^ 2 / 4 = -((16 * K) ^ 2 / 4) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]; nlinarith
      have hr_small : rWarmup n ε α ≤ 9 / 10 := by
        rw [rWarmup_def]
        have hsum_le : 1 / Real.sqrt n + Real.log (1 / (1 - ε)) /
            Real.sqrt (max 1 (Real.log (n * ε ^ 2))) ≤ 1 / Real.sqrt n + 2 * ε := by
          have hlog_nn' := log_one_div_one_sub_nonneg hε0 hε_lt1
          have h1s : 1 ≤ Real.sqrt (max 1 (Real.log (n * ε ^ 2))) :=
            Real.one_le_sqrt.mpr (le_max_left _ _)
          exact add_le_add le_rfl ((div_le_self hlog_nn' h1s).trans hlog1e)
        have hstep1 : (K / tPrimeWarmup n ε α) * (1 / Real.sqrt n +
            Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))) ≤
            K * (1 / Real.sqrt n + 2 * ε) :=
          mul_le_mul (div_le_self (by positivity) (one_le_tPrimeWarmup n ε α)) hsum_le
            (by positivity) (by positivity)
        have hsum3 : 1 / Real.sqrt n + 2 * ε ≤ 3 * Real.exp (-(16 * K) ^ 2 / 4) := by
          linarith [hε_le.trans hexp4, hn_4.trans hexp4]
        have hstep2 : K * (1 / Real.sqrt n + 2 * ε) ≤ 3 * (K * Real.exp (-(16 * K) ^ 2 / 4)) := by
          nlinarith [show 0 ≤ K by positivity]
        linarith
      linarith
    let B_log := Real.log (n * ε ^ 2)
    have hBlog_lb : Real.log n / 2 < B_log := by
      have hlog := Real.log_lt_log (Real.sqrt_pos.mpr hn_pos) hsqn_lt
      rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos] at hlog; linarith
    have hBlog_gt : 128 * K ^ 2 < B_log := by linarith
    have ht_ge : Real.sqrt B_log / 2 ≤ tPrimeWarmup n ε α := by
      rw [tPrimeWarmup_def, show Real.sqrt B_log / 2 = Real.sqrt (B_log / 4) by
        rw [Real.sqrt_div (by nlinarith : 0 ≤ B_log), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt (le_max_of_le_right ?_)
      have h12_gt : 1 < Real.log (12 / α) := by
        rw [show (12 : ℝ) / α = 4 / (α / 3) by ring]
        exact (one_lt_log_four_div (by positivity) (by linarith)).1
      have hlog12 : Real.log (Real.log (12 / α)) ≤ K := by
        have h1 := (one_lt_log_four_div (by positivity : 0 < α / 3) (by linarith)).2
        have hK_ge : max 1 (Real.log (16 / (α / 3))) ≤ K := by
          rw [show K = cWarmup (α / 3) from rfl, cWarmup_def]
          nlinarith [le_max_left 1 (Real.log (16 / (α / 3))),
            sq_nonneg (max 1 (Real.log (16 / (α / 3))) - 1)]
        have hlog_eq : Real.log (12 / α) = Real.log (4 / (α / 3)) := by congr 1; ring
        have hle_sub := Real.log_le_sub_one_of_pos (zero_lt_one.trans h12_gt)
        linarith
      nlinarith
    have hK_sqn : K / Real.sqrt n ≤ 1 / 10 := by
      have hexp_ge : 20 * K ≤ Real.sqrt n := by
        have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg (16 * K)) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, div_one, pow_zero, pow_one] at hsum
        have hK2_le_4 : K ^ 2 ≤ K ^ 4 := by
          have : 0 ≤ K ^ 2 * (K ^ 2 - 1) := mul_nonneg (sq_nonneg K) (by nlinarith); linarith
        have hpow2 : (20 * K) ^ 2 ≤ ((16 * K) ^ 2) ^ 2 / 2 := by nlinarith
        have hsq_exp : (20 * K) ^ 2 ≤ Real.exp ((16 * K) ^ 2) := by
          have : 1 + (16 * K) ^ 2 + ((16 * K) ^ 2) ^ 2 / (2 : ℝ) ≤ Real.exp ((16 * K) ^ 2) := by
            simpa [Nat.cast_ofNat] using hsum
          nlinarith [sq_nonneg (16 * K)]
        exact (Real.le_sqrt_of_sq_le hsq_exp).trans (Real.sqrt_le_sqrt hn_big.le)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]; linarith
    have hB_pos : 0 < B_log := by nlinarith
    have hB1 : 1 ≤ B_log := by nlinarith
    have hlog1e_B : 0 ≤ Real.log (1 / (1 - ε)) / Real.sqrt B_log := by
      rw [← max_eq_right hB1]; exact hlog1e_nn
    have hr_exp : rWarmup n ε α ≤ K / Real.sqrt n + 2 * K * Real.log (1 / (1 - ε)) / B_log := by
      rw [rWarmup_def, max_eq_right hB1]
      have hterm1 : (K / tPrimeWarmup n ε α) * (1 / Real.sqrt n) ≤ K * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_tPrimeWarmup n ε α))
          (by positivity)
      have hterm2 : (K / tPrimeWarmup n ε α) * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) ≤
          (K / (Real.sqrt B_log / 2)) * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) ht_ge) hlog1e_B
      have heq_r : (K / (Real.sqrt B_log / 2)) * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) =
          2 * K * Real.log (1 / (1 - ε)) / B_log := by
        have hsqB : Real.sqrt B_log * Real.sqrt B_log = B_log := Real.mul_self_sqrt hB_pos.le
        rw [div_mul_div_comm, div_eq_div_iff (by positivity) hB_pos.ne']
        calc K * Real.log (1 / (1 - ε)) * B_log
            = K * Real.log (1 / (1 - ε)) * (Real.sqrt B_log * Real.sqrt B_log) := by rw [hsqB]
          _ = 2 * K * Real.log (1 / (1 - ε)) * (Real.sqrt B_log / 2 * Real.sqrt B_log) := by ring
      have hmul_eq : K / tPrimeWarmup n ε α *
            (1 / Real.sqrt n + Real.log (1 / (1 - ε)) / Real.sqrt B_log) =
          K / tPrimeWarmup n ε α * (1 / Real.sqrt n) +
            K / tPrimeWarmup n ε α * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) := by ring
      rw [hmul_eq]; linarith [show K * (1 / Real.sqrt n) = K / Real.sqrt n by ring]
    have hB_lt_log : B_log ≤ 4 * K * Real.log (1 / (1 - ε)) := by
      have hgt : 8 / 10 < 2 * K * Real.log (1 / (1 - ε)) / B_log := by linarith
      rw [lt_div_iff₀ hB_pos] at hgt; linarith
    have hrad_le : 2 * Real.sqrt (2 * Real.log (4 * n / α)) ≤ 8 * Real.sqrt B_log := by
      calc 2 * Real.sqrt (2 * Real.log (4 * n / α))
          ≤ 2 * Real.sqrt (16 * B_log) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
        _ = 8 * Real.sqrt B_log := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
    have h4 : 8 * Real.sqrt B_log ≤ 32 * K * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) := by
      have hsqB : Real.sqrt B_log * Real.sqrt B_log = B_log := Real.mul_self_sqrt hB_pos.le
      rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hB_pos), mul_assoc, hsqB]; linarith
    have hcP_ge : 32 * K ≤ cPrimeWarmup α := thirtytwo_cWarmup_le_cPrimeWarmup α
    have h_mul : cPrimeWarmup α * (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) ≤
        cPrimeWarmup α * warmupRate n ε := by
      have hterm0 : 0 ≤ 1 / Real.sqrt n := div_nonneg zero_le_one (Real.sqrt_nonneg n)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hterm0) (cPrimeWarmup_pos α).le
    have h_mid : 32 * K * (Real.log (1 / (1 - ε)) / Real.sqrt B_log) ≤
        cPrimeWarmup α * (Real.log (1 / (1 - ε)) / Real.sqrt (max 1 B_log)) := by
      rw [max_eq_right hB1]; exact mul_le_mul_of_nonneg_right hcP_ge hlog1e_B
    exact (hrad_le.trans h4).trans (h_mid.trans h_mul)

/-- Proposition `prop:unknown-sigma` (`main.tex:1170`). -/
theorem prop_unknown_sigma :
    (∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ) (_ : 0 < α) (_ : α ≤ 1) (_ : 0 ≤ ε)
      (_ : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciWarmup2 n ε α).set z}) ∧
    (∃ C > (0 : ℝ), ∀ {n : ℕ} (_ : 1 ≤ n) {θ σ α ε : ℝ} (_ : 0 < σ)
      (_ : C / n ≤ α) (_ : α ≤ 1) (_ : 0 ≤ ε) (_ : ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n)
      {M : Measure RStar} (_ : M ∈ realisableModel (normalDist θ σ) 0 ε),
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M)
          {z | (ciWarmup2 n ε α).length z ≤
            ENNReal.ofReal (cPrimeWarmup α * σ *
              (1 / Real.sqrt n +
                Real.log (1 / (1 - ε)) / Real.sqrt (max 1 (Real.log (n * ε ^ 2)))))}) := by
  have hε_conv : ∀ {n : ℕ} {α ε : ℝ}, 0 < α →
      ε ≤ 1 - 4 * Real.logb 2 (24 / α) / n → ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n :=
    fun {n α ε} hα0 hε ↦ hε.trans (by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlog : Real.logb 2 (8 / α) ≤ Real.logb 2 (24 / α) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
      gcongr)
  constructor
  · intro n hn θ σ α ε hσ hα0 hα1 hε0 hε1 M hM
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let μ := Measure.pi fun _ : Fin n ↦ M; have hε1_8 := hε_conv hα0 hε1
    have hε1' : ε ≤ 1 - 4 * Real.logb 2 (8 / (α / 3)) / n := by
      simpa [show (8 : ℝ) / (α / 3) = 24 / α by ring] using hε1
    obtain ⟨hε_lt1, _, _⟩ := eps_lt_one_and_mm hn hα0 hα1 hε1_8
    by_cases hr : rWarmup n ε α ≤ 9 / 10
    · have hn_large := cWarmup_le_of_rWarmup_le hn hα0 hα1 hε0 hε_lt1 hr
      obtain ⟨B₁, hB1_prob, hB1_good⟩ := cor_sigma_CI_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
      have hcov := prop_all_param_known_a hn hσ (by positivity : 0 < α / 3)
        (by linarith) hε0 hε1' hM
      let G₂ := {z : Fin n → RStar | θ ∈ (ciWarmup n σ (α / 3) (tPrimeWarmup n ε α)).set z}
      have ht'_nn : 0 ≤ tPrimeWarmup n ε α :=
        (zero_lt_one.trans_le (one_le_tPrimeWarmup n ε α)).le
      have hB2_prob : μ G₂ᶜ ≤ ENNReal.ofReal (α / 3) :=
        compl_prob_le_of_ge_one_sub μ ((ciWarmup n σ (α / 3) _).measurableSet_mem θ)
          (by positivity) (by linarith) (hcov.trans (measure_mono fun z hz ↦ hz _ ht'_nn))
      refine prob_ge_one_sub_of_compl_le μ ((ciWarmup2 n ε α).measurableSet_mem θ) hα0.le
        (fun z hz ↦ ?_) ((union_prob_le μ (by positivity) (by positivity) hB1_prob hB2_prob).trans
          (ENNReal.ofReal_le_ofReal (by linarith)))
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      obtain ⟨hobs, _, _, _, hσ_le_R⟩ := hB1_good z hnot.1
      have hmem : θ ∈ (ciWarmup n σ (α / 3) (tPrimeWarmup n ε α)).set z := by
        by_contra h; exact hnot.2 h
      apply hz; change θ ∈ (ciWarmup2 n ε α).set z
      rw [ConfidenceInterval.mem_set_iff, ciWarmup2_lower, ciWarmup2_upper, ite_eq_left hr,
        ite_eq_left hr, ite_eq_left hobs, ite_eq_left hobs, sigmaHatR0_eq_coe_of_nonempty hr hobs]
      rw [ConfidenceInterval.mem_set_iff, ciWarmup_lower, ciWarmup_upper] at hmem
      obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
      rw [sigmaHatR0_eq_coe_of_nonempty hr hobs, EReal.coe_le_coe_iff] at hσ_le_R
      rw [hqm, hqp, ereal_sub_coe_le_coe_iff, coe_le_ereal_add_coe_iff, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff] at hmem
      conv_lhs => rw [hqp, ← EReal.coe_mul, ← EReal.coe_sub]
      conv_rhs => rw [hqm, ← EReal.coe_mul, ← EReal.coe_add]
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_right hσ_le_R ht'_nn
      exact ⟨by linarith, by linarith⟩
    · refine prob_ge_one_sub_of_compl_le μ ((ciWarmup2 n ε α).measurableSet_mem θ) hα0.le
        (fun z hz ↦ ?_) ((union_prob_le μ (by positivity) (by positivity)
          (realisableModel_Zmax_le_theta hn hα0 hα1 hM (by simpa using hε1_8)
            (by rw [← ofReal_measureReal, normalDist_Ioi_self θ hσ]))
          (realisableModel_Zmin_ge_theta hn hα0 hα1 hM (by simpa using hε1_8)
            (by rw [← ofReal_measureReal, normalDist_Iio_self θ hσ]))).trans
          (ENNReal.ofReal_le_ofReal (by linarith)))
      by_contra hnot; rw [Set.mem_union, not_or] at hnot; apply hz
      change θ ∈ (ciWarmup2 n ε α).set z
      rw [ConfidenceInterval.mem_set_iff, ciWarmup2_lower, ciWarmup2_upper,
        ite_eq_right hr, ite_eq_right hr]
      exact ⟨(not_le.mp hnot.2).le, (not_le.mp hnot.1).le⟩
  · refine ⟨9000000, by norm_num, fun {n} hn {θ σ α ε} hσ hαC hα1 hε0 hε1 {M} hM ↦ ?_⟩
    have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
    let μ := Measure.pi fun _ : Fin n ↦ M; have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαC
    have hε1_8 := hε_conv hα0 hε1
    obtain ⟨hε_lt1, hε_mm, _⟩ := eps_lt_one_and_mm hn hα0 hα1 hε1_8
    by_cases hr : rWarmup n ε α ≤ 9 / 10
    · have hn_large := cWarmup_le_of_rWarmup_le hn hα0 hα1 hε0 hε_lt1 hr
      obtain ⟨B₁, hB1_prob, hB1_good⟩ := sigma_ub_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
      obtain ⟨B₂, hB2_prob, hB2_good⟩ := cor_sigma_CI_event hn hσ hα0 hα1 hε0 hε1 hn_large hM
      refine prob_ge_one_sub_of_compl_le μ ((ciWarmup2 n ε α).measurable_length measurableSet_Iic)
        hα0.le (fun z hz ↦ ?_) ((union_prob_le μ (by positivity) (by positivity)
          hB1_prob hB2_prob).trans (ENNReal.ofReal_le_ofReal (by linarith)))
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      obtain ⟨hobs, h_ub⟩ := hB1_good z hnot.1; obtain ⟨_, _, _, hL_le, _⟩ := hB2_good z hnot.2
      have hr_pos : 0 < 1 - rWarmup n ε α := by linarith
      have ht_ne : tPrimeWarmup n ε α ≠ 0 := (zero_lt_one.trans_le (one_le_tPrimeWarmup n ε α)).ne'
      obtain ⟨hqm, hqp⟩ := Qn_eq_coe_toReal_of_nonempty hobs (zero_lt_qWarmup n (α / 3) _)
      have hR_le : sigmaHatR0Real n ε α z ≤ σ / (1 - rWarmup n ε α) := by
        have hLR : (sigmaHatL0 n ε α z).toReal = sigmaHatR0Real n ε α z * (1 - rWarmup n ε α) := by
          have hd : sigmaHatL0 n ε α z =
              ((sigmaHatR0Real n ε α z * (1 - rWarmup n ε α) : ℝ) : EReal) := by
            rw [sigmaHatL0_def, hqm, hqp, ← EReal.coe_sub, ← EReal.coe_div]
            dsimp [sigmaHatR0Real]; congr 1; field_simp [ht_ne, hr_pos.ne']; ring
          rw [hd, EReal.toReal_coe]
        have hL_real : (sigmaHatL0 n ε α z).toReal ≤ σ := by
          have heq_l : sigmaHatL0 n ε α z = ((sigmaHatL0 n ε α z).toReal : EReal) := by
            rw [sigmaHatL0_def, hqm, hqp, ← EReal.coe_sub, ← EReal.coe_div, EReal.toReal_coe]
          rwa [heq_l, EReal.coe_le_coe_iff] at hL_le
        rw [le_div_iff₀ hr_pos]; linarith
      have h_diff_r : sigmaHatR0Real n ε α z - σ ≤ 10 * σ * rWarmup n ε α := by
        have h1 : σ / (1 - rWarmup n ε α) - σ = σ * rWarmup n ε α / (1 - rWarmup n ε α) := by
          field_simp [hr_pos.ne']; ring
        have hr_nn : 0 ≤ rWarmup n ε α := by
          rw [rWarmup_def]; have := warmupRate_nonneg (n := n) hε0 hε_lt1
          have := one_le_cWarmup (α / 3); have := one_le_tPrimeWarmup n ε α; positivity
        have h2 : σ * rWarmup n ε α / (1 - rWarmup n ε α) ≤ σ * rWarmup n ε α / (1 / 10) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        linarith
      apply hz; change (ciWarmup2 n ε α).length z ≤ _
      rw [ConfidenceInterval.length_def, ciWarmup2_lower, ciWarmup2_upper, ite_eq_left hr,
        ite_eq_left hr, ite_eq_left hobs, ite_eq_left hobs, sigmaHatR0_eq_coe_of_nonempty hr hobs]
      have hlo_eq : QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) -
          (sigmaHatR0Real n ε α z : EReal) * (tPrimeWarmup n ε α : EReal) =
          (((QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal -
            sigmaHatR0Real n ε α z * tPrimeWarmup n ε α : ℝ) : EReal) := by
        conv_lhs => rw [hqp, ← EReal.coe_mul, ← EReal.coe_sub]
      have hhi_eq : QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α)) +
          (sigmaHatR0Real n ε α z : EReal) * (tPrimeWarmup n ε α : EReal) =
          (((QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal +
            sigmaHatR0Real n ε α z * tPrimeWarmup n ε α : ℝ) : EReal) := by
        conv_lhs => rw [hqm, ← EReal.coe_mul, ← EReal.coe_add]
      rw [hlo_eq, hhi_eq, intervalLength_coe_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht_nn : 0 ≤ tPrimeWarmup n ε α := (zero_lt_one.trans_le (one_le_tPrimeWarmup n ε α)).le
      have hr_mul : 2 * cWarmup (α / 3) * σ * warmupRate n ε +
          2 * (10 * σ * rWarmup n ε α) * tPrimeWarmup n ε α =
          22 * cWarmup (α / 3) * σ * warmupRate n ε := by
        rw [rWarmup_def]; dsimp [warmupRate]; field_simp [ht_ne]; ring
      have h22 : 22 * cWarmup (α / 3) ≤ cPrimeWarmup α := by
        rw [cPrimeWarmup_def]
        nlinarith [Real.one_le_exp (sq_nonneg (16 * cWarmup (α / 3))), one_le_cWarmup (α / 3)]
      have hrate_nn := warmupRate_nonneg (n := n) hε0 hε_lt1
      have hsum : (QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal -
            (QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal +
            2 * σ * tPrimeWarmup n ε α +
            2 * (sigmaHatR0Real n ε α z - σ) * tPrimeWarmup n ε α ≤
            22 * cWarmup (α / 3) * σ * warmupRate n ε := by
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_diff_r zero_le_two) ht_nn
        linarith
      have hcalc : (QnMinus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal +
            sigmaHatR0Real n ε α z * tPrimeWarmup n ε α -
            ((QnPlus z (qWarmup n (α / 3) (tPrimeWarmup n ε α))).toReal -
              sigmaHatR0Real n ε α z * tPrimeWarmup n ε α) ≤
            22 * cWarmup (α / 3) * σ * warmupRate n ε := by linarith
      exact hcalc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h22 hσ.le) hrate_nn)
    · obtain ⟨hZmax, hZmin⟩ := max_min_bounds hn hσ hα0 hα1 hM hε_mm
      let rad := σ * Real.sqrt (2 * Real.log (4 * n / α))
      refine prob_ge_one_sub_of_compl_le μ ((ciWarmup2 n ε α).measurable_length measurableSet_Iic)
        hα0.le (fun z hz ↦ ?_) ((union_prob_le μ (by positivity) (by positivity)
          hZmax hZmin).trans (ENNReal.ofReal_le_ofReal (by linarith)))
      by_contra hnot; rw [Set.mem_union, not_or] at hnot; apply hz
      change (ciWarmup2 n ε α).length z ≤ _
      rw [ConfidenceInterval.length_def, ciWarmup2_lower, ciWarmup2_upper,
        ite_eq_right hr, ite_eq_right hr]
      refine (intervalLength_mono (not_lt.mp hnot.2) (not_lt.mp hnot.1)).trans ?_
      rw [intervalLength_coe_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have harith := prop_unknown_sigma_large_r_arith hn hα0 hα1 hε0 hε_lt1 hαC (not_le.mp hr)
      have hrad_eq : θ + rad - (θ - rad) = σ * (2 * Real.sqrt (2 * Real.log (4 * n / α))) := by
        dsimp [rad]; ring
      nlinarith [mul_le_mul_of_nonneg_left harith hσ.le]


end Papers.arxiv_2609_28336

end
