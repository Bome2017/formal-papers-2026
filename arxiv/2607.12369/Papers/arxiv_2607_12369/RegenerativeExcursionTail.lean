module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2607_12369.RegenerativeTalagrand

import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.Independence.MontgomerySmith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regenerative Talagrand Excursion Concentration (`lemma_talagrand`)

Formalizes the regenerative excursion decomposition, stationary moment comparisons, and the
regenerative excursion Talagrand concentration inequality
(`monotoneStepSumDiscrepancy_talagrand_tail`, `ratHalfIntervalSumDiscrepancy_talagrand_tail`) of
Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point
Detection for Markov Chains via Adaptive Clustering"* (`arXiv:2607.12369v1`), under standard
Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

private lemma one_fifth_le_log_five_fourths : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (1 / 5 : ℝ) ^ 5 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hp.trans_le (by linarith))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h5)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hp.trans_le (by linarith))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma prob_le_exp_of_le_half_and_mul_exp {p x : ℝ} (hp_half : p ≤ 1 / 2)
    (hx : 0 ≤ x) (hp_mul : p ≤ 50 * Real.exp (-x)) : p ≤ Real.exp (-x / 1000) := by
  rcases le_or_gt x (1000 * Real.log 2) with hle | hgt
  · calc p ≤ 1 / 2 := hp_half
      _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
      _ ≤ Real.exp (-x / 1000) := Real.exp_le_exp.mpr (by linarith)
  · have hlog50 : Real.log 50 ≤ 6 * Real.log 2 :=
      (Real.log_le_log (by norm_num) (by norm_num : (50 : ℝ) ≤ 2 ^ 6)).trans_eq (by
        rw [Real.log_pow]; norm_num)
    have hexp50 : (50 : ℝ) ≤ Real.exp ((999 / 1000) * x) :=
      (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    calc p ≤ 50 * Real.exp (-x) := hp_mul
      _ ≤ Real.exp ((999 / 1000) * x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hexp50 (Real.exp_nonneg _)
      _ = Real.exp (-x / 1000) := by rw [← Real.exp_add]; congr 1; ring

private lemma bddAbove_partialSum_of_le {E ι : Type*} {M : ℕ}
    {f : ι → (ℕ → E × Bool) → ℝ} {C : (ℕ → E × Bool) → ℝ} (hC : ∀ q b, |f q b| ≤ C b)
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (m : ℕ) (ω : ℕ → E × Bool) :
    BddAbove (Set.range fun q : ι ↦
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f q (B k ω)|) := by
  refine ⟨∑ k : Fin M, C (B k ω), ?_⟩
  rintro _ ⟨q, rfl⟩
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f q (B k ω)|
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), |f q (B k ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ, |f q (B k ω)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
          (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ k : Fin M, C (B k ω) := Finset.sum_le_sum fun k _ ↦ hC q (B k ω)

lemma expect_maxPartialSup_excursionBlock_le {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M) {κ_ρ : ℝ} (hκ_ρ : 0 < κ_ρ)
    {P_ex P₀ : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P_ex] [IsProbabilityMeasure P₀]
    (hE2_int : Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex)
    {E2 : ℝ} (hE2_pos : 0 < E2) (hE2_eq : ∫ b, regenCycleReal b ^ 2 ∂P_ex ≤ E2)
    (π : Measure E) [IsProbabilityMeasure π]
    (hcenter : ∀ q : ι, ∫ b, regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b ∂P_ex = 0)
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (hBm : ∀ k, Measurable (B k))
    (hB_law : ∀ k, P₀.map (B k) = P_ex) (hB_ind : iIndepFun B P₀) :
    ∫ ω, maxPartialSup (fun q b ↦ regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b) B ω ∂P₀ ≤
      80000 * κ_ρ + 2500000 * √((M : ℝ) * E2) +
        2 * (M : ℝ) * ∫ b, (if κ_ρ < regenCycleReal b then regenCycleReal b else 0) ∂P_ex := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let f : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
    regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
  let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if regenCycleReal b ≤ κ_ρ then f q b else 0
  let φ_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if κ_ρ < regenCycleReal b then f q b else 0
  let f_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_lo q b - ∫ b', φ_lo q b' ∂P_ex
  let f_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_hi q b - ∫ b', φ_hi q b' ∂P_ex
  have hφ_lo_m (q : ι) : Measurable (φ_lo q) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hφ_hi_m (q : ι) : Measurable (φ_hi q) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hf_lo_m (q : ι) : Measurable (f_lo q) := (hφ_lo_m q).sub measurable_const
  have hf_hi_m (q : ι) : Measurable (f_hi q) := (hφ_hi_m q).sub measurable_const
  have hrcr_int : Integrable regenCycleReal P_ex :=
    ((integrable_const (1 : ℝ)).add hE2_int).mono' measurable_regenCycleReal.aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by
        rw [Real.norm_of_nonneg (regenCycleReal_nonneg b)]
        change regenCycleReal b ≤ 1 + regenCycleReal b ^ 2
        nlinarith [sq_nonneg (regenCycleReal b - 1)])
  have hφ_lo_bdd (q : ι) (b : ℕ → E × Bool) : |φ_lo q b| ≤ κ_ρ := by
    dsimp only [φ_lo]; split_ifs with hle
    · exact (abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b).trans hle
    · simp [hκ_ρ.le]
  have hf_lo_bdd (q : ι) (b : ℕ → E × Bool) : |f_lo q b| ≤ 2 * κ_ρ := by
    have hφ_lo_int : Integrable (φ_lo q) P_ex :=
      (integrable_const κ_ρ).mono' (hφ_lo_m q).aestronglyMeasurable
        (Eventually.of_forall fun b' ↦ by rw [Real.norm_eq_abs]; exact hφ_lo_bdd q b')
    have h2 : |∫ b', φ_lo q b' ∂P_ex| ≤ κ_ρ :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hφ_lo_int.abs (integrable_const κ_ρ) (hφ_lo_bdd q)).trans_eq (by simp))
    exact (abs_sub (φ_lo q b) (∫ b', φ_lo q b' ∂P_ex)).trans (by linarith [hφ_lo_bdd q b])
  let w_hi : (ℕ → E × Bool) → ℝ := fun b ↦ if κ_ρ < regenCycleReal b then regenCycleReal b else 0
  have hw_hi_m : Measurable w_hi :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      measurable_regenCycleReal measurable_const
  have hw_hi_int : Integrable w_hi P_ex :=
    hrcr_int.mono' hw_hi_m.aestronglyMeasurable (Eventually.of_forall fun b ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [w_hi]; split_ifs <;>
        [exact regenCycleReal_nonneg b; exact le_rfl])]
      dsimp only [w_hi]; split_ifs
      · exact le_rfl
      · exact regenCycleReal_nonneg b)
  have hφ_hi_int (q : ι) : Integrable (φ_hi q) P_ex :=
    hw_hi_int.mono' (hφ_hi_m q).aestronglyMeasurable (Eventually.of_forall fun b ↦ by
      rw [Real.norm_eq_abs]; dsimp only [φ_hi, w_hi]; split_ifs
      · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b
      · simp)
  have hbdd_lo : ∀ i : Fin M, ∀ᵐ ω ∂P₀, BddAbove (Set.range fun q : ι ↦ |f_lo q (B i ω)|) :=
    fun i ↦ Eventually.of_forall fun ω ↦ ⟨2 * κ_ρ, by rintro _ ⟨q, rfl⟩; exact hf_lo_bdd q (B i ω)⟩
  let S : ℝ := √((M : ℝ) * E2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hMpos hE2_pos)
  have hME2_sq : (M : ℝ) * E2 = S ^ 2 :=
    (Real.sq_sqrt (mul_nonneg hMpos.le hE2_pos.le)).symm
  let v : ℝ := 100 * κ_ρ + 100 * S
  have hv_pos : 0 < v := by positivity
  let t₀ : ℝ := 30 * (288 * S + v)
  have hp_eighth : P₀.real {ω | t₀ < maxPartialSup f_lo B ω} ≤ 1 / 8 := by
    have hms := measureReal_maxPartialSup_gt_le_thirty_mul hf_lo_m hB_ind
      (fun i j ↦ ⟨(hBm i).aemeasurable, (hBm j).aemeasurable, (hB_law i).trans (hB_law j).symm⟩)
      hbdd_lo t₀
    rw [show t₀ / 30 = 288 * S + v by dsimp only [t₀]; ring] at hms
    let Z : (ℕ → E × Bool) → ℝ := fun ω ↦ ⨆ q : ι, |∑ k : Fin M, f_lo q (B k ω)|
    have hpart_eq : partialSup f_lo B M = Z := by
      ext ω; rw [partialSup_def]; congr 1; funext q; congr 1
      exact Finset.sum_congr (Finset.filter_true_of_mem fun k _ ↦ k.2) fun _ _ ↦ rfl
    have hEZ : ∫ ω, Z ω ∂P₀ ≤ 288 * S :=
      expect_sup_truncated_block_le hφ h0 h1 hmono hM κ_ρ hκ_ρ.le hE2_int E2 hE2_eq π B hBm hB_law
        hB_ind
    have hφ_lo_int (q : ι) : Integrable (φ_lo q) P_ex :=
      (integrable_const κ_ρ).mono' (hφ_lo_m q).aestronglyMeasurable
        (Eventually.of_forall fun b' ↦ by rw [Real.norm_eq_abs]; exact hφ_lo_bdd q b')
    have hf_mean (q : ι) (k : Fin M) : ∫ ω, f_lo q (B k ω) ∂P₀ = 0 := by
      have hev := integral_map (hBm k).aemeasurable (hf_lo_m q).aestronglyMeasurable (μ := P₀)
      rw [hB_law k] at hev
      exact hev.symm.trans (by
        change ∫ b, (φ_lo q b - ∫ b', φ_lo q b' ∂P_ex) ∂P_ex = 0
        rw [integral_sub (hφ_lo_int q) (integrable_const _), integral_const,
          probReal_univ, one_smul, sub_self])
    have hsub_ev : {ω | 288 * S + v < partialSup f_lo B M ω} ⊆
        {ω | ∫ ω', Z ω' ∂P₀ + v ≤ Z ω} := fun ω hω ↦ by
      rw [hpart_eq] at hω; change 288 * S + v < Z ω at hω
      change ∫ ω', Z ω' ∂P₀ + v ≤ Z ω; linarith
    have hbq := measureReal_iSup_abs_sum_ge_le_bousquet hBm hB_ind hf_lo_m
      (by positivity : 0 ≤ 2 * κ_ρ) hf_lo_bdd hf_mean hv_pos.le
    let σsq : ℝ := ⨆ q : ι, ∑ k : Fin M, ∫ ω, (f_lo q (B k ω)) ^ 2 ∂P₀
    have hσ_le : σsq ≤ (M : ℝ) * E2 := by
      refine ciSup_le fun q ↦ ?_
      have hk_le (k : Fin M) : ∫ ω, (f_lo q (B k ω)) ^ 2 ∂P₀ ≤ E2 := by
        have hev := integral_map (hBm k).aemeasurable
          ((hf_lo_m q).pow_const 2).aestronglyMeasurable (μ := P₀)
        rw [hB_law k] at hev; rw [hev.symm]
        set μq := ∫ b', φ_lo q b' ∂P_ex
        have hφsq_int : Integrable (fun b ↦ φ_lo q b ^ 2) P_ex :=
          (integrable_const (κ_ρ ^ 2)).mono' ((hφ_lo_m q).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun b ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hφ_lo_bdd q b) 2)
        have hvar_eq : ∫ b, (f_lo q b) ^ 2 ∂P_ex = (∫ b, φ_lo q b ^ 2 ∂P_ex) - μq ^ 2 := by
          have hexp : (fun b ↦ (f_lo q b) ^ 2) =
              fun b ↦ (φ_lo q b ^ 2 - 2 * μq * φ_lo q b) + μq ^ 2 := funext fun b ↦ by
            dsimp only [f_lo, μq]; ring
          rw [hexp,
            integral_add (f := fun b ↦ φ_lo q b ^ 2 - 2 * μq * φ_lo q b) (g := fun _ ↦ μq ^ 2)
              (hφsq_int.sub ((hφ_lo_int q).const_mul (2 * μq))) (integrable_const _),
            integral_sub hφsq_int ((hφ_lo_int q).const_mul (2 * μq)), integral_const_mul,
            integral_const, probReal_univ, one_smul]
          change (∫ b, φ_lo q b ^ 2 ∂P_ex) - 2 * μq * μq + μq ^ 2 = _; ring
        rw [hvar_eq]
        have hle_rcr : ∫ b, φ_lo q b ^ 2 ∂P_ex ≤ E2 :=
          (integral_mono hφsq_int hE2_int fun b ↦ by
            dsimp only [φ_lo]; split_ifs
            · rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b) 2
            · simp).trans hE2_eq
        linarith [sq_nonneg μq]
      exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hEZ_nn : 0 ≤ ∫ ω', Z ω' ∂P₀ :=
      integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hσ_nn : 0 ≤ σsq := Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _
    have hden_pos : 0 < 2 * (σsq + 2 * (2 * κ_ρ) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ_ρ) * v := by
      positivity
    have hden_le : 2 * (σsq + 2 * (2 * κ_ρ) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ_ρ) * v ≤
        2 * S ^ 2 + 2304 * κ_ρ * S + (4 / 3) * κ_ρ * v := by
      nlinarith [hσ_le, hEZ, hME2_sq, hκ_ρ.le]
    have hnum_ge :
        8 * (2 * (σsq + 2 * (2 * κ_ρ) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ_ρ) * v) ≤ v ^ 2 := by
      dsimp only [v] at hden_le ⊢
      nlinarith [hden_le, sq_nonneg κ_ρ, sq_nonneg S, mul_pos hκ_ρ hS_pos]
    have hexp_le8 :
        Real.exp (-(v ^ 2 / (2 * (σsq + 2 * (2 * κ_ρ) * ∫ ω', Z ω' ∂P₀) +
          (2 / 3) * (2 * κ_ρ) * v))) ≤ Real.exp (-8) :=
      Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hden_pos).mpr hnum_ge))
    have he8 : 30 * Real.exp (-8) ≤ 1 / 8 := by
      have h21 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h28 : (2 : ℝ) ^ 8 ≤ Real.exp 8 :=
        (pow_le_pow_left₀ zero_le_two h21 8).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 8)]; linarith
    exact hms.trans ((mul_le_mul_of_nonneg_left
      ((measureReal_mono hsub_ev).trans (hbq.trans hexp_le8)) (by norm_num)).trans he8)
  have hms_lo_m : Measurable (maxSingleSup f_lo B) := by
    have heq : maxSingleSup f_lo B =
        (Finset.univ : Finset (Option (Fin M))).sup' Finset.univ_nonempty fun o ω ↦
          match o with
          | none => (0 : ℝ)
          | some k => ⨆ q : ι, |f_lo q (B k ω)| := funext fun ω ↦ by
      rw [Finset.sup'_apply, maxSingleSup_def]
      congr 1; funext o; cases o <;> rfl
    rw [heq]
    refine Finset.measurable_sup' Finset.univ_nonempty fun o _ ↦ ?_
    cases o with
    | none => exact measurable_const
    | some k =>
      exact Measurable.iSup fun q ↦ continuous_abs.measurable.comp ((hf_lo_m q).comp (hBm k))
  have hms_lo_bdd (ω : ℕ → E × Bool) : maxSingleSup f_lo B ω ≤ 2 * κ_ρ := by
    rw [maxSingleSup_def]; refine Finset.sup'_le _ _ fun o _ ↦ ?_
    cases o with
    | none => simp [hκ_ρ.le]
    | some k => exact ciSup_le fun q ↦ hf_lo_bdd q (B k ω)
  have hms_lo_int : Integrable (maxSingleSup f_lo B) P₀ :=
    (integrable_const (2 * κ_ρ)).mono' hms_lo_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (maxSingleSup_nonneg f_lo B ω)]; exact hms_lo_bdd ω)
  have hEm_lo : ∫ ω, maxPartialSup f_lo B ω ∂P₀ ≤ 8 * (t₀ + 2 * κ_ρ) :=
    (integral_maxPartialSup_le hf_lo_m (fun k ↦ (hBm k).aemeasurable) hB_ind hbdd_lo
      hms_lo_int (by positivity) hp_eighth).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right ((integral_mono hms_lo_int (integrable_const (2 * κ_ρ))
          hms_lo_bdd).trans_eq (by simp)) t₀) (by norm_num))
  let U_hi : (ℕ → E × Bool) → ℝ := fun ω ↦ ∑ k : Fin M, (w_hi (B k ω) + ∫ b', w_hi b' ∂P_ex)
  have hU_hi_int : Integrable U_hi P₀ ∧ ∫ ω, U_hi ω ∂P₀ = 2 * (M : ℝ) * ∫ b', w_hi b' ∂P_ex := by
    have hk_int (k : Fin M) : Integrable (fun ω ↦ w_hi (B k ω)) P₀ ∧
        ∫ ω, w_hi (B k ω) ∂P₀ = ∫ b', w_hi b' ∂P_ex := by
      have hev := integrable_map_measure hw_hi_m.aestronglyMeasurable (hBm k).aemeasurable (μ := P₀)
      have hi_eq := integral_map (hBm k).aemeasurable hw_hi_m.aestronglyMeasurable (μ := P₀)
      rw [hB_law k] at hev hi_eq; exact ⟨hev.mp hw_hi_int, hi_eq.symm⟩
    refine ⟨integrable_finsetSum _ fun k _ ↦ (hk_int k).1.add (integrable_const _), ?_⟩
    dsimp only [U_hi]
    rw [integral_finsetSum _ (f := fun k ω ↦ w_hi (B k ω) + ∫ b', w_hi b' ∂P_ex)
      fun k _ ↦ (hk_int k).1.add (integrable_const _)]
    simp_rw [integral_add (hk_int _).1 (integrable_const _), (hk_int _).2, integral_const,
      probReal_univ, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hhi_pt (ω : ℕ → E × Bool) : maxPartialSup f_hi B ω ≤ U_hi ω := by
    simp_rw [maxPartialSup_def, partialSup_def]
    refine Finset.sup'_le _ _ fun m _ ↦ ciSup_le fun q ↦ ?_
    have h2' := abs_integral_le_integral_abs.trans (integral_mono (hφ_hi_int q).abs hw_hi_int
      fun b' ↦ by dsimp only [φ_hi, w_hi]; split_ifs
                  · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b'
                  · simp)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ Finset.univ) fun _ _ _ ↦ abs_nonneg _).trans
      (Finset.sum_le_sum fun k _ ↦
        (abs_sub (φ_hi q (B k ω)) (∫ b', φ_hi q b' ∂P_ex)).trans (by
          have h1' : |φ_hi q (B k ω)| ≤ w_hi (B k ω) := by
            dsimp only [φ_hi, w_hi]; split_ifs
            · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π _
            · simp
          linarith)))
  have hm_lo : Measurable (maxPartialSup f_lo B) := by
    have heq : maxPartialSup f_lo B =
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun m ω ↦
          ⨆ q : ι, |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f_lo q (B k ω)| :=
      funext fun ω ↦ by
        rw [Finset.sup'_apply, maxPartialSup_def]; congr 1; funext m; rw [partialSup_def]
    rw [heq]
    exact Finset.measurable_sup' Finset.nonempty_range_add_one fun m _ ↦
      Measurable.iSup fun q ↦ continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hf_lo_m q).comp (hBm k))
  have hm_hi : Measurable (maxPartialSup f_hi B) := by
    have heq : maxPartialSup f_hi B =
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun m ω ↦
          ⨆ q : ι, |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f_hi q (B k ω)| :=
      funext fun ω ↦ by
        rw [Finset.sup'_apply, maxPartialSup_def]; congr 1; funext m; rw [partialSup_def]
    rw [heq]
    exact Finset.measurable_sup' Finset.nonempty_range_add_one fun m _ ↦
      Measurable.iSup fun q ↦ continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hf_hi_m q).comp (hBm k))
  have hint_lo : Integrable (maxPartialSup f_lo B) P₀ :=
    integrable_maxPartialSup_of_integrable_maxSingleSup hf_lo_m (fun k ↦ (hBm k).aemeasurable)
      hbdd_lo hms_lo_int
  have hint_hi : Integrable (maxPartialSup f_hi B) P₀ :=
    hU_hi_int.1.mono' hm_hi.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (maxPartialSup_nonneg f_hi B ω)]; exact hhi_pt ω)
  have hint_f : Integrable (maxPartialSup f B) P₀ :=
    (hint_lo.add hint_hi).mono'
      (measurable_maxPartialSup_regenInitSum (fun q ↦ (hφ q).sub measurable_const)
        hBm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (maxPartialSup_nonneg f B ω)]
        exact maxPartialSup_trunc_split hφ h0 h1 hrcr_int π hcenter B κ_ρ ω)
  have hsum_int := integral_mono hint_f (hint_lo.add hint_hi)
    (maxPartialSup_trunc_split hφ h0 h1 hrcr_int π hcenter B κ_ρ)
  dsimp only [Pi.add_apply] at hsum_int
  rw [integral_add hint_lo hint_hi] at hsum_int
  have hEm_hi := (integral_mono hint_hi hU_hi_int.1 hhi_pt).trans_eq hU_hi_int.2
  have h8 : 8 * (t₀ + 2 * κ_ρ) ≤ 80000 * κ_ρ + 2500000 * √((M : ℝ) * E2) := by
    dsimp only [t₀, v, S]; linarith [hκ_ρ, Real.sqrt_nonneg ((M : ℝ) * E2)]
  linarith

/-! ### 4. Regenerative Excursion Decomposition and Stationary Moments -/

private lemma monotoneStepSumDiscrepancy_le_excursionDecomp {E ι : Type*} [MeasurableSpace E]
    [Nonempty ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (π : Measure E) [IsProbabilityMeasure π]
    {n M : ℕ} (hM : 0 < M) (x₀ : E) {ω : ℕ → E × Bool} (hω : ∀ k, splitVisit k ω ≠ ⊤) :
    let B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool) :=
      fun k u ↦ excursionPath x₀ (nummelinPostRegen k.1 u)
    let B' : Fin (M + 1) → (ℕ → E × Bool) → (ℕ → E × Bool) :=
      fun k u ↦ excursionPath x₀ (nummelinPostRegen k.1 u)
    let g : ι → E → ℝ := fun q y ↦ φ q y - ∫ z, φ q z ∂π
    monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π ≤
      regenCycleReal ω +
      maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B ω +
      ((Finset.univ : Finset (Fin (M + 1))).sup' Finset.univ_nonempty
        fun k ↦ regenCycleReal (B' k ω)) +
      if M < regenBlockCount 1 n ω then (n : ℝ) else 0 := by
  intro B B' g
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hnn1 : 0 ≤ regenCycleReal ω := regenCycleReal_nonneg ω
  have hnn2 : 0 ≤ maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B ω := maxPartialSup_nonneg _ _ _
  have hnn3 : 0 ≤ (Finset.univ : Finset (Fin (M + 1))).sup' Finset.univ_nonempty
      fun k ↦ regenCycleReal (B' k ω) :=
    (regenCycleReal_nonneg _).trans (Finset.le_sup' (fun k ↦ regenCycleReal (B' k ω))
      (Finset.mem_univ (0 : Fin (M + 1))))
  by_cases hlt : M < regenBlockCount 1 n ω
  · rw [ite_eq_left hlt]; linarith [monotoneStepSumDiscrepancy_le hφ h0 h1 n (fun k ↦ (ω k).1) π]
  · rw [ite_eq_right hlt]; push Not at hlt
    obtain ⟨he, _⟩ := regenBlockEnd_strictMono hω
    obtain ⟨hbd_le, hbd_gt⟩ := regenBlockEnd_bounds hω n
    set N := regenBlockCount 1 n ω
    refine ciSup_le fun q ↦ ?_
    have hq_unit := int_unit_bnds π (hφ q) (h0 q) (h1 q)
    have hg_bnd (y : E) : |g q y| ≤ 1 := abs_le.mpr ⟨by linarith [h0 q y], by linarith [h1 q y]⟩
    by_cases hinit : regenBlockEnd 1 0 ω ≤ n
    · have hdecomp := sum_range_eq_regenBlock_decomposition zero_lt_one (g q) he hinit
      have h1' := abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π ω
      have h2' : |∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω| ≤
          maxPartialSup (fun q' b ↦ regenInitSum 1 (g q') b) B ω := by
        have hsum_eq : ∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω =
            ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < N), regenInitSum 1 (g q) (B k ω) := by
          rw [Finset.sum_congr rfl fun k _ ↦ by
            rw [← (nummelinPostRegen_identities (hω k) (hω (k + 1)) (g q)).1,
              ← (excursionPath_invariants x₀ (nummelinPostRegen k ω) (g q)).2.2.2]]
          refine Finset.sum_bij (fun k hk ↦ (⟨k,
            lt_of_lt_of_le (Finset.mem_range.mp hk) hlt⟩ : Fin M))
            (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun k hk ↦ ⟨k.1, Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq, maxPartialSup_def]
        exact ((le_ciSup (bddAbove_partialSum_of_le
          (fun q' b ↦ abs_regenInitSum_centered_le_regenCycleReal (hφ q') (h0 q') (h1 q') π b)
          B N ω) q).trans_eq (partialSup_def _ _ _ _).symm).trans (Finset.le_sup'
            (fun k ↦ partialSup (fun q' b ↦ regenInitSum 1 (g q') b) B k ω)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt)))
      have h3' : |regenTailSum 1 n (g q) ω| ≤
          (Finset.univ : Finset (Fin (M + 1))).sup' Finset.univ_nonempty
            fun k ↦ regenCycleReal (B' k ω) := by
        rw [regenTailSum_def]
        have hsum1 : ∑ _i ∈ Finset.Ico (regenBlockEnd 1 N ω) n, (1 : ℝ) =
            ((n - regenBlockEnd 1 N ω : ℕ) : ℝ) := by simp
        have hle_diff : ((n - regenBlockEnd 1 N ω : ℕ) : ℝ) ≤
            ((regenBlockEnd 1 (N + 1) ω - regenBlockEnd 1 N ω : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hbd_gt.le _
        have htail_le : |∑ i ∈ Finset.Ico (regenBlockEnd 1 N ω) n, g q (ω i).1| ≤
            regenCycleReal (B' ⟨N, Nat.lt_succ_of_le hlt⟩ ω) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hg_bnd _).trans
            (hsum1.trans_le (hle_diff.trans_eq
              ((nummelinPostRegen_identities (hω N) (hω (N + 1)) (g q)).2.symm.trans
                (excursionPath_invariants x₀ (nummelinPostRegen N ω) (g q)).2.2.1.symm))))
        exact htail_le.trans (Finset.le_sup' (fun k ↦ regenCycleReal (B' k ω)) (Finset.mem_univ _))
      calc |∑ i ∈ Finset.range n, g q (ω i).1|
          = |regenInitSum 1 (g q) ω + (∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω) +
              regenTailSum 1 n (g q) ω| := by rw [hdecomp]
        _ ≤ |regenInitSum 1 (g q) ω| + |∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω| +
              |regenTailSum 1 n (g q) ω| := by
            linarith [abs_add_le (regenInitSum 1 (g q) ω +
              ∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω) (regenTailSum 1 n (g q) ω),
              abs_add_le (regenInitSum 1 (g q) ω)
                (∑ k ∈ Finset.range N, regenBlockSum 1 (g q) k ω)]
        _ ≤ _ := by linarith
    · push Not at hinit
      have hsum1 : ∑ _i ∈ Finset.range n, (1 : ℝ) = (n : ℝ) := by simp
      have hle_b0 : (n : ℝ) ≤ (regenBlockEnd 1 0 ω : ℝ) := by exact_mod_cast hinit.le
      have hle_rcr : |∑ i ∈ Finset.range n, g q (ω i).1| ≤ regenCycleReal ω := by
        rw [regenCycleReal_eq_regenBlockEnd_zero]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hg_bnd _).trans
          (hsum1.trans_le hle_b0))
      linarith

private lemma stationary_regen_moments {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E}
    {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) :
    let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
    let P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
    let E₁ := ∫ ω, regenCycleReal ω ∂Pa
    let E₂ := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
    let E₀ := ∫ ω, regenCycleReal ω ∂P₀
    let ρ_o := regenOrliczMax κ hC δ hδ1 Ψ hmin π
    1 ≤ E₁ ∧ 1 ≤ E₂ ∧ E₁ ^ 2 ≤ E₂ ∧ 1 < ρ_o ∧ E₀ ≤ ρ_o ∧ E₁ ≤ ρ_o ∧
      MemOrliczPsi 1 regenCycleReal P₀ ∧ psiOrliczNorm 1 regenCycleReal P₀ ≤ ρ_o ∧
      MemOrliczPsi 1 regenCycleReal Pa ∧ psiOrliczNorm 1 regenCycleReal Pa ≤ ρ_o := by
  intro Pa P₀ E₁ E₂ E₀ ρ_o
  obtain ⟨_, _, h1g, h2g, hcs, _, _⟩ := integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  obtain ⟨hmπ, _⟩ := memOrliczPsi_regenCycleReal_splitInitLaw_of_invariant hinv hreg
  obtain ⟨hmA, _⟩ := memOrliczPsi_regenCycleReal_splitAtomLaw hreg
  have ha : (fun ω : ℕ → E × Bool ↦ |regenCycleReal ω|) = regenCycleReal :=
    funext fun ω ↦ abs_of_nonneg (regenCycleReal_nonneg ω)
  exact ⟨h1g, h2g, hcs,
    (inv_log_two_le_psiOrliczNorm_regenCycleReal hreg.2.2.1 hmA).2.trans_le (le_max_right _ _),
    (ha ▸ integral_abs_le_psiOrliczNorm_one measurable_regenCycleReal.aestronglyMeasurable
      hmπ).trans (le_max_left _ _),
    (ha ▸ integral_abs_le_psiOrliczNorm_one measurable_regenCycleReal.aestronglyMeasurable
      hmA).trans (le_max_right _ _),
    hmπ, le_max_left _ _, hmA, le_max_right _ _⟩

private lemma measureReal_rcr_gt_le_of_orlicz {E : Type*} [MeasurableSpace E]
    {P : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P]
    (hMem : MemOrliczPsi 1 regenCycleReal P) {ρ₀ : ℝ} (hNorm : psiOrliczNorm 1 regenCycleReal P ≤
      ρ₀)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω : ℕ → E × Bool | u < regenCycleReal ω} ≤ 2 * Real.exp (-u / ρ₀) := by
  have hsub : {ω : ℕ → E × Bool | u < regenCycleReal ω} ⊆
      {ω : ℕ → E × Bool | u ≤ |regenCycleReal ω|} := fun ω hω ↦ by
    change u < regenCycleReal ω at hω; change u ≤ |regenCycleReal ω|
    rw [abs_of_nonneg (regenCycleReal_nonneg ω)]; exact hω.le
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 regenCycleReal P) with hs0 | hs_pos
  · rw [le_antisymm ((measureReal_mono hsub).trans
      (measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_one
        measurable_regenCycleReal.aestronglyMeasurable hMem hs0.symm hu).le) measureReal_nonneg]
    positivity
  · refine (measureReal_mono hsub).trans ((measureReal_abs_ge_le_of_memOrliczPsi zero_lt_one
      measurable_regenCycleReal.aestronglyMeasurable hMem hs_pos hu.le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
    rw [Real.rpow_one, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hu.le hs_pos hNorm)

/-! ### 5. Regenerative Excursion Talagrand Concentration Inequality (`lemma_talagrand`) -/

/-- Universal constant `κ₀ > 4 e` in the regenerative excursion Talagrand inequality. -/
def talagrandConst : ℝ := 20000000000

lemma talagrandConst_def : talagrandConst = 20000000000 := rfl

/-- Verification that `4 * Real.exp 1 < talagrandConst`. -/
theorem four_mul_exp_one_lt_talagrandConst : 4 * Real.exp 1 < talagrandConst := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [talagrandConst_def]; linarith

private lemma rcr_hi_integral_le {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1}
    {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
    (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) (x₀ : E) {κ_ρ : ℝ} (_hκ_ρ : 0 < κ_ρ) :
    ∫ b, (if κ_ρ < regenCycleReal b then regenCycleReal b else 0)
      ∂(splitAtomLaw κ hC δ hδ1 Ψ hmin).map (excursionPath x₀) ≤
      Real.exp (-κ_ρ * lam / 2) * regenKappaLambda κ hC δ hδ1 Ψ hmin lam := by
  set Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
  obtain ⟨hi1, _, _, _, _, _, _⟩ := integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  let w_hi : (ℕ → E × Bool) → ℝ := fun b ↦ if κ_ρ < regenCycleReal b then regenCycleReal b else 0
  have hw_m : Measurable w_hi :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      measurable_regenCycleReal measurable_const
  have hev := integral_map (measurable_excursionPath x₀).aemeasurable hw_m.aestronglyMeasurable
    (μ := Pa)
  simp_rw [show ∀ w, w_hi (excursionPath x₀ w) = w_hi w from fun w ↦ by
    dsimp only [w_hi]; rw [(excursionPath_invariants x₀ w (0 : E → ℝ)).2.2.1]] at hev
  rw [hev]
  refine (integral_mono (hi1.mono' hw_m.aestronglyMeasurable (Eventually.of_forall fun w ↦ by
    dsimp only [w_hi]; split_ifs <;> simp))
    ((hreg.2.2.2.1.const_mul (2 / lam)).const_mul (Real.exp (-κ_ρ * lam / 2))) fun w ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_const_mul, regenKappaLambda_def]; ring)
  have hl : 0 < lam := hreg.2.1
  dsimp only [w_hi]; split_ifs with hlt
  · have h1' : (lam / 2) * regenCycleReal w ≤ Real.exp ((lam / 2) * regenCycleReal w) := by
      linarith [Real.add_one_le_exp ((lam / 2) * regenCycleReal w)]
    have h2' : regenCycleReal w ≤ (2 / lam) * Real.exp ((lam / 2) * regenCycleReal w) :=
      calc regenCycleReal w = (2 / lam) * ((lam / 2) * regenCycleReal w) := by field_simp [hl.ne']
        _ ≤ (2 / lam) * Real.exp ((lam / 2) * regenCycleReal w) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
    have h3' : Real.exp ((lam / 2) * regenCycleReal w) =
        Real.exp (-(lam / 2) * regenCycleReal w) * Real.exp (lam * regenCycleReal w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4' : Real.exp (-(lam / 2) * regenCycleReal w) ≤ Real.exp (-κ_ρ * lam / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc regenCycleReal w
        ≤ (2 / lam) * (Real.exp (-(lam / 2) * regenCycleReal w) *
            Real.exp (lam * regenCycleReal w)) := h3' ▸ h2'
      _ ≤ (2 / lam) * (Real.exp (-κ_ρ * lam / 2) * Real.exp (lam * regenCycleReal w)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h4' (Real.exp_nonneg _)) (by positivity)
      _ = Real.exp (-κ_ρ * lam / 2) * (2 / lam * Real.exp (lam * regenCycleReal w)) := by ring
  · positivity

private lemma excursionPath_pushforward_props {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1}
    {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
    {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) (x₀ : E) :
    let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
    let P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
    let P_ex := Pa.map (excursionPath x₀)
    IsProbabilityMeasure P_ex ∧
    (Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex ∧
      ∫ b, regenCycleReal b ^ 2 ∂P_ex = ∫ ω, regenCycleReal ω ^ 2 ∂Pa) ∧
    (MemOrliczPsi 1 regenCycleReal P_ex ∧
      psiOrliczNorm 1 regenCycleReal P_ex ≤ regenOrliczMax κ hC δ hδ1 Ψ hmin π) ∧
    (∀ k : ℕ, P₀.map (fun ω ↦ excursionPath x₀ (nummelinPostRegen k ω)) = P_ex) ∧
    iIndepFun (fun k ω ↦ excursionPath x₀ (nummelinPostRegen k ω)) P₀ := by
  intro Pa P₀ P_ex
  have _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  have _ := isProbabilityMeasure_nummelinLiftMeasure π hC hmin.eps_nonneg hδ1
  obtain ⟨_, hi2, _, _, _, _, _⟩ := integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  obtain ⟨_, _, _, _, _, _, _, _, hmA, hnA⟩ := stationary_regen_moments hinv hreg
  have hinit_fin := splitInitLaw_splitRegenTime_ne_top_of_invariant hinv hreg
  have haf := ae_splitVisit_ne_top_of_splitRegenTime_ne_top hreg.2.2.1 hinit_fin
  have hP_ex : IsProbabilityMeasure P_ex :=
    (Measure.isProbabilityMeasure_map_iff (measurable_excursionPath x₀).aemeasurable).mpr
      inferInstance
  have hE2_ex : Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex ∧
      ∫ b, regenCycleReal b ^ 2 ∂P_ex = ∫ ω, regenCycleReal ω ^ 2 ∂Pa := by
    have hcomp : ((fun b ↦ regenCycleReal b ^ 2) ∘ excursionPath x₀) =
        fun w ↦ regenCycleReal w ^ 2 := funext fun w ↦ by
      dsimp only [Function.comp]; rw [(excursionPath_invariants x₀ w (0 : E → ℝ)).2.2.1]
    have hpt (w : ℕ → E × Bool) :
        regenCycleReal (excursionPath x₀ w) ^ 2 = regenCycleReal w ^ 2 := by
      rw [(excursionPath_invariants x₀ w (0 : E → ℝ)).2.2.1]
    have hev := integrable_map_measure
      ((measurable_regenCycleReal.pow_const 2).aestronglyMeasurable)
      (measurable_excursionPath x₀).aemeasurable (μ := Pa)
    have hi_eq := integral_map (measurable_excursionPath x₀).aemeasurable
      ((measurable_regenCycleReal.pow_const 2).aestronglyMeasurable) (μ := Pa)
    rw [hcomp] at hev
    simp_rw [hpt] at hi_eq
    exact ⟨hev.mpr hi2, hi_eq⟩
  have hMem_ex : MemOrliczPsi 1 regenCycleReal P_ex ∧
      psiOrliczNorm 1 regenCycleReal P_ex ≤ regenOrliczMax κ hC δ hδ1 Ψ hmin π := by
    have heOrlicz : eOrliczPsiNorm 1 regenCycleReal P_ex = eOrliczPsiNorm 1 regenCycleReal Pa := by
      have hlint (c : ℝ≥0) :
          ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|regenCycleReal ω| / (c : ℝ))) ∂P_ex =
            ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|regenCycleReal ω| / (c : ℝ))) ∂Pa := by
        have hm_psi : Measurable (fun ω : ℕ → E × Bool ↦
            ENNReal.ofReal (psiOrlicz 1 (|regenCycleReal ω| / (c : ℝ)))) := by
          simp_rw [psiOrlicz_def, Real.rpow_one]
          exact ((((continuous_abs.measurable.comp measurable_regenCycleReal).div_const
            (c : ℝ)).exp).sub measurable_const).ennreal_ofReal
        rw [lintegral_map hm_psi (measurable_excursionPath x₀)]
        simp_rw [fun w ↦ (excursionPath_invariants x₀ w (0 : E → ℝ)).2.2.1]
      rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
      simp_rw [hlint]
    refine ⟨memOrliczPsi_iff.mpr (heOrlicz ▸ memOrliczPsi_iff.mp hmA), ?_⟩
    rw [psiOrliczNorm_def, heOrlicz, ← psiOrliczNorm_def]; exact hnA
  exact ⟨hP_ex, hE2_ex, hMem_ex,
    fun k ↦ (hasLaw_nummelinRegenBlock κ hC hmin (nummelinLiftMeasure π hC δ)
      (measurable_excursionPath x₀) (haf k)).map_eq,
    iIndepFun_nummelinRegenBlock κ hC hmin (nummelinLiftMeasure π hC δ)
      (measurable_excursionPath x₀) (fun {_} hs ↦ measurableSet_excursionPath_stop x₀ hs) haf⟩

private lemma measurable_regenBlockCount_one {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (regenBlockCount 1 n (S := E)) := by
  have hm_ep (k : ℕ) : Measurable (regenEpoch 1 k (S := E)) := by
    have : regenEpoch 1 k (S := E) = fun ω ↦ splitVisit k ω + 1 :=
      funext fun ω ↦ regenEpoch_one_eq_splitVisit_add_one k ω
    rw [this]; exact (measurable_splitVisit k).add measurable_const
  have hm_be (k : ℕ) : Measurable (regenBlockEnd 1 k (S := E)) := by
    have : regenBlockEnd 1 k (S := E) = fun ω ↦ (regenEpoch 1 k ω).untopD 0 := funext fun ω ↦ by
      rw [regenBlockEnd_one, regenSum_def]
    rw [this]; exact (measurable_of_countable _).comp (hm_ep k)
  have hcard_eq : regenBlockCount 1 n (S := E) = fun ω ↦
      ∑ k ∈ Finset.range n,
        if regenEpoch 1 (k + 1) ω ≠ ⊤ ∧ regenBlockEnd 1 (k + 1) ω ≤ n then (1 : ℕ) else 0 :=
    funext fun ω ↦ by rw [regenBlockCount_def, Finset.card_filter]
  rw [hcard_eq]
  exact Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (((measurableSet_singleton ⊤).compl.preimage (hm_ep (k + 1))).inter
      (measurableSet_Iic.preimage (hm_be (k + 1)))) measurable_const measurable_const

private lemma mul_exp_quarter_le_four_sqrt {n_r E₁ E₂ : ℝ} (hn_pos : 0 < n_r)
    (hE1_ge1 : 1 ≤ E₁) (hE2_pos : 0 < E₂) :
    n_r * Real.exp (-(1 / 4) * E₁ * (n_r / E₂)) ≤ 4 * √(n_r * E₂) := by
  have hE1_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one hE1_ge1
  rcases le_or_gt E₂ n_r with hE2_le_n | hn_lt_E2
  · set x := (1 / 4 : ℝ) * E₁ * (n_r / E₂)
    have hx_pos : 0 < x := by positivity
    have hx_eq : -(1 / 4 : ℝ) * E₁ * (n_r / E₂) = -x := by dsimp only [x]; ring
    rw [hx_eq]
    have hexp_inv : Real.exp (-x) ≤ x⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])
    have h1' : n_r * Real.exp (-x) ≤ 4 * E₂ :=
      (mul_le_mul_of_nonneg_left hexp_inv hn_pos.le).trans
        ((by dsimp only [x]; field_simp [hE1_pos.ne', hE2_pos.ne', hn_pos.ne'] :
          n_r * x⁻¹ = 4 * E₂ / E₁).trans_le (div_le_self (by positivity) hE1_ge1))
    have h2' : E₂ ≤ √(n_r * E₂) :=
      (Real.sqrt_sq hE2_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt ((sq E₂).trans_le (mul_le_mul_of_nonneg_right hE2_le_n hE2_pos.le)))
    linarith
  · have hexp_le1 : Real.exp (-(1 / 4) * E₁ * (n_r / E₂)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (1 / 4 : ℝ) * E₁ * (n_r / E₂) := by positivity
        linarith)
    have h2' : n_r ≤ √(n_r * E₂) :=
      (Real.sqrt_sq hn_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt ((sq n_r).trans_le (mul_le_mul_of_nonneg_left hn_lt_E2.le hn_pos.le)))
    nlinarith

private lemma talagrand_prob_le_half {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C}
    {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ}
    {lam : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam)
    {n : ℕ} (hn2 : 2 ≤ n) {κ_ρ : ℝ}
    (hκ_gt : (5 / 4 : ℝ) * √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ)
    {t : ℝ} (ht : 0 < t) :
    let P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
    let κ₀ := talagrandConst
    P₀.real {ω | t + κ₀ * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ <
      monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤ 1 / 2 := by
  intro P₀ κ₀
  have _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  have _ := isProbabilityMeasure_nummelinLiftMeasure π hC hmin.eps_nonneg hδ1
  set Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
  set E₁ := ∫ ω, regenCycleReal ω ∂Pa
  set E₂ := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
  set E₀ := ∫ ω, regenCycleReal ω ∂P₀
  set κLam := regenKappaLambda κ hC δ hδ1 Ψ hmin lam
  set R := regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ
  have hκ₀_eq : κ₀ = 20000000000 := rfl
  have hκ₀_pos : 0 < κ₀ := by rw [hκ₀_eq]; norm_num
  obtain ⟨hE1_ge1, hE2_ge1, _, _, _, _, hmπ, _, _, _⟩ := stationary_regen_moments hinv hreg
  have hE1_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one hE1_ge1
  have hE2_pos : 0 < E₂ := lt_of_lt_of_le zero_lt_one hE2_ge1
  have hE0_nn : 0 ≤ E₀ := integral_nonneg regenCycleReal_nonneg
  have hσ_pos : 0 < √E₂ := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hE2_ge1)
  have hκ_ρ_pos : 0 < κ_ρ := lt_trans (by positivity) hκ_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_ge : (1 / 5 : ℝ) ≤ Real.log (κ_ρ / √E₂) :=
    one_fifth_le_log_five_fourths.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hσ_pos).mpr (by linarith)))
  have hR_ge_init : 2 * (E₁ + E₀) ≤ R := by
    dsimp only [R]; rw [regenRademacherBound_def]; have := hreg.2.2.2.2
    linarith [show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂) +
      √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) by positivity,
      show 0 ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by positivity]
  have hR_ge_κρ : κ₀ * (κ_ρ / 5) ≤ R := by
    dsimp only [R]; rw [regenRademacherBound_def]; have := hreg.2.2.2.2
    nlinarith [show 0 ≤ 2 * (E₁ + E₀) by positivity,
      show 0 ≤ √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) by positivity,
      show 0 ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by positivity,
      show κ_ρ / 5 ≤ κ_ρ * Real.log (κ_ρ / √E₂) by nlinarith]
  have hR_ge_sqrt : κ₀ * (√((n : ℝ) * E₂) / 3) ≤ R := by
    dsimp only [R]; rw [regenRademacherBound_def]; have := hreg.2.2.2.2
    have h5' : √((n : ℝ) * E₂) / 3 ≤ √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) := by
      calc √((n : ℝ) * E₂) / 3 = √((1 / 9 : ℝ) * ((n : ℝ) * E₂)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 9), show √(1 / 9 : ℝ) = 1 / 3 by
              rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
        _ ≤ √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_pos hn_pos hE2_pos])
    nlinarith [show 0 ≤ 2 * (E₁ + E₀) by positivity,
      show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂)) by positivity,
      show 0 ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by positivity]
  have hR_ge_tail : (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam ≤ R := by
    dsimp only [R]; rw [regenRademacherBound_def]
    linarith [show 0 ≤ 2 * (E₁ + E₀) by positivity,
      show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂) +
        √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) by positivity]
  have hR_pos : 0 < R := by linarith
  set M : ℕ := ⌈2 * (n : ℝ) / E₁⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_le_3n : (M : ℝ) ≤ 3 * (n : ℝ) := by
    have hceil : (M : ℝ) ≤ 2 * (n : ℝ) / E₁ + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) / E₁)).le
    have hdiv : 2 * (n : ℝ) / E₁ ≤ 2 * (n : ℝ) := div_le_self (by positivity) hE1_ge1
    linarith
  have hME2_le : √((M : ℝ) * E₂) ≤ 2 * √((n : ℝ) * E₂) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (hM_le_3n.trans (show 3 * (n : ℝ) ≤ 4 * (n : ℝ) by linarith)) hE2_pos.le)).trans_eq (by
      rw [show (4 : ℝ) * (n : ℝ) * E₂ = (4 : ℝ) * ((n : ℝ) * E₂) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
  have _ : Nonempty E := π.nonempty_of_neZero
  set x₀ : E := Classical.arbitrary E
  obtain ⟨hP_ex, hE2_ex, _, hB_law_nat, hB_ind_nat⟩ := excursionPath_pushforward_props hinv hreg x₀
  have hinit_fin := splitInitLaw_splitRegenTime_ne_top_of_invariant hinv hreg
  have haf := ae_splitVisit_ne_top_of_splitRegenTime_ne_top hreg.2.2.1 hinit_fin
  let B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool) :=
    fun k ω ↦ excursionPath x₀ (nummelinPostRegen k.1 ω)
  let B' : Fin (M + 1) → (ℕ → E × Bool) → (ℕ → E × Bool) :=
    fun k ω ↦ excursionPath x₀ (nummelinPostRegen k.1 ω)
  have hBm (k : Fin M) : Measurable (B k) :=
    (measurable_excursionPath x₀).comp (measurable_nummelinPostRegen k.1)
  have hB'm (k : Fin (M + 1)) : Measurable (B' k) :=
    (measurable_excursionPath x₀).comp (measurable_nummelinPostRegen k.1)
  have hB_law (k : Fin M) : P₀.map (B k) = Pa.map (excursionPath x₀) := hB_law_nat k.1
  have hB'_law (k : Fin (M + 1)) : P₀.map (B' k) = Pa.map (excursionPath x₀) := hB_law_nat k.1
  have hB_ind : iIndepFun B P₀ := hB_ind_nat.precomp Fin.val_injective
  have hcenter (q : ι) :
      ∫ b, regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b ∂Pa.map (excursionPath x₀) = 0 :=
    integral_excursion_regenInitSum_centered_eq_zero x₀ hinv hreg (hφ q) (h0 q) (h1 q)
  let g : ι → E → ℝ := fun q y ↦ φ q y - ∫ z, φ q z ∂π
  let T₁ : (ℕ → E × Bool) → ℝ := regenCycleReal
  let T₂ : (ℕ → E × Bool) → ℝ := maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B
  let T₃ : (ℕ → E × Bool) → ℝ := fun ω ↦
    (Finset.univ : Finset (Fin (M + 1))).sup' Finset.univ_nonempty fun k ↦ regenCycleReal (B' k ω)
  let T₄ : (ℕ → E × Bool) → ℝ := fun ω ↦ if M < regenBlockCount 1 n ω then (n : ℝ) else 0
  have hT₁_int : Integrable T₁ P₀ ∧ ∫ ω, T₁ ω ∂P₀ = E₀ :=
    ⟨hmπ.integrable zero_lt_one measurable_regenCycleReal.aestronglyMeasurable, rfl⟩
  have hT₂_m : Measurable T₂ :=
    measurable_maxPartialSup_regenInitSum (fun q ↦ (hφ q).sub measurable_const) hBm
  have hT₂_int : Integrable T₂ P₀ ∧ ∫ ω, T₂ ω ∂P₀ ≤
      80000 * κ_ρ + 5000000 * √((n : ℝ) * E₂) + 6 * (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam := by
    have hrcr_ex : Integrable regenCycleReal (Pa.map (excursionPath x₀)) :=
      ((integrable_const (1 : ℝ)).add hE2_ex.1).mono' measurable_regenCycleReal.aestronglyMeasurable
        (Eventually.of_forall fun b ↦ by
          rw [Real.norm_of_nonneg (regenCycleReal_nonneg b)]
          change regenCycleReal b ≤
            1 + regenCycleReal b ^ 2; nlinarith [sq_nonneg (regenCycleReal b - 1)])
    have hint_T2 : Integrable T₂ P₀ := by
      have hB_rcr (k : Fin M) : Integrable (fun ω ↦ regenCycleReal (B k ω)) P₀ := by
        have hev := integrable_map_measure measurable_regenCycleReal.aestronglyMeasurable
          (hBm k).aemeasurable (μ := P₀)
        rw [hB_law k] at hev; exact hev.mp hrcr_ex
      refine (integrable_finsetSum Finset.univ fun k _ ↦ hB_rcr k).mono'
        hT₂_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (maxPartialSup_nonneg _ _ _)]
      simp_rw [maxPartialSup_def, partialSup_def]
      exact Finset.sup'_le _ _ fun _ _ ↦ ciSup_le fun q ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ Finset.univ) fun _ _ _ ↦ abs_nonneg _).trans
          (Finset.sum_le_sum fun k _ ↦
            abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π (B k ω)))
    refine ⟨hint_T2, ?_⟩
    have hnn_int : 0 ≤ ∫ b, (if κ_ρ < regenCycleReal b then regenCycleReal b else 0)
        ∂Pa.map (excursionPath x₀) :=
      integral_nonneg fun b ↦ by split_ifs <;> [exact regenCycleReal_nonneg b; exact le_rfl]
    have hM_mul2 : 2 * (M : ℝ) * ∫ b,
      (if κ_ρ < regenCycleReal b then regenCycleReal b else 0) ∂Pa.map (excursionPath x₀) ≤
        6 * (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam :=
      (mul_le_mul (show 2 * (M : ℝ) ≤ 6 * (n : ℝ) by linarith)
        (rcr_hi_integral_le hreg x₀ hκ_ρ_pos) hnn_int (by positivity)).trans_eq
        (by dsimp only [κLam]; ring)
    linarith [expect_maxPartialSup_excursionBlock_le hφ h0 h1 hmono hM_pos hκ_ρ_pos
      hE2_ex.1 hE2_pos hE2_ex.2.le π hcenter B hBm hB_law hB_ind]
  have hT₃_m : Measurable T₃ := by
    dsimp only [T₃]
    convert Finset.measurable_sup' Finset.univ_nonempty fun k _ ↦
      measurable_regenCycleReal.comp (hB'm k) using 1
    ext ω; simp
  have hT₃_nn (ω : ℕ → E × Bool) : 0 ≤ T₃ ω :=
    (regenCycleReal_nonneg _).trans (Finset.le_sup' (fun k ↦ regenCycleReal (B' k ω))
      (Finset.mem_univ (0 : Fin (M + 1))))
  have hT₃_int : Integrable T₃ P₀ ∧ ∫ ω, T₃ ω ∂P₀ ≤ 2 * √((n : ℝ) * E₂) := by
    have hk_sq (k : Fin (M + 1)) : Integrable (fun ω ↦ regenCycleReal (B' k ω) ^ 2) P₀ ∧
        ∫ ω, regenCycleReal (B' k ω) ^ 2 ∂P₀ = E₂ := by
      have hev := integrable_map_measure
        ((measurable_regenCycleReal.pow_const 2).aestronglyMeasurable)
        (hB'm k).aemeasurable (μ := P₀)
      have hi_eq := integral_map (hB'm k).aemeasurable
        ((measurable_regenCycleReal.pow_const 2).aestronglyMeasurable) (μ := P₀)
      rw [hB'_law k] at hev hi_eq
      exact ⟨hev.mp hE2_ex.1, hi_eq.symm.trans hE2_ex.2⟩
    have hsum_sq_int := integrable_finsetSum Finset.univ fun k _ ↦ (hk_sq k).1
    have hT₃_sq_le (ω : ℕ →
      E × Bool) : T₃ ω ^ 2 ≤ ∑ k : Fin (M + 1), regenCycleReal (B' k ω) ^ 2 := by
      have h1' : T₃ ω ≤ √(∑ k : Fin (M + 1), regenCycleReal (B' k ω) ^ 2) :=
        Finset.sup'_le _ _ fun k _ ↦ (Real.sqrt_sq (regenCycleReal_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (regenCycleReal (B' j ω)))
            (Finset.mem_univ k)))
      exact (pow_le_pow_left₀ (hT₃_nn ω) h1' 2).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hT₃_sq_int : Integrable (fun ω ↦ T₃ ω ^ 2) P₀ :=
      hsum_sq_int.mono' (hT₃_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hT₃_sq_le ω)
    have hT₃_1_int : Integrable T₃ P₀ :=
      ((integrable_const (1 : ℝ)).add hT₃_sq_int).mono' hT₃_m.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hT₃_nn ω)]
          change T₃ ω ≤ 1 + T₃ ω ^ 2; nlinarith [sq_nonneg (T₃ ω - 1)])
    refine ⟨hT₃_1_int, ?_⟩
    have hsq_bound : (∫ ω, T₃ ω ∂P₀) ^ 2 ≤ 4 * ((n : ℝ) * E₂) :=
      (integral_sq_cs hT₃_1_int hT₃_sq_int).trans
        ((integral_mono hT₃_sq_int hsum_sq_int hT₃_sq_le).trans
          (by rw [integral_finsetSum _ fun k _ ↦ (hk_sq k).1]; simp_rw [(hk_sq _).2]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by push_cast; linarith
              exact (mul_le_mul_of_nonneg_right hM1 hE2_pos.le).trans_eq (by ring)))
    exact (Real.le_sqrt_of_sq_le hsq_bound).trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
  have hrbc_m : Measurable (regenBlockCount 1 n (S := E)) := measurable_regenBlockCount_one n
  have hT₄_int : Integrable T₄ P₀ ∧ ∫ ω, T₄ ω ∂P₀ ≤ 4 * √((n : ℝ) * E₂) := by
    have hset_m : MeasurableSet {ω : ℕ → E × Bool | M < regenBlockCount 1 n ω} :=
      hrbc_m (MeasurableSet.of_discrete (s := Set.Ioi M))
    refine ⟨(integrable_const (n : ℝ)).mono'
      (Measurable.ite hset_m measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [T₄]; split_ifs <;> simp [hn_pos.le]), ?_⟩
    have hind_eq : T₄ = {ω | M < regenBlockCount 1 n ω}.indicator (fun _ ↦ (n : ℝ)) := by
      ext ω; dsimp only [T₄, Set.indicator, mem_ofPred_eq]; split_ifs <;> rfl
    rw [hind_eq, integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_regenBlockCount_gt_le hreg hinit_fin n)
      hn_pos.le).trans (mul_exp_quarter_le_four_sqrt hn_pos hE1_ge1 hE2_pos)
  let Z' : (ℕ → E × Bool) → ℝ := fun ω ↦ monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π
  have hZ'_m : Measurable Z' :=
    (measurable_monotoneStepSumDiscrepancy hφ n π).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))
  have hZ'_nn (ω : ℕ → E × Bool) : 0 ≤ Z' ω := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hZ'_int : Integrable Z' P₀ :=
    (integrable_const (n : ℝ)).mono' hZ'_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hZ'_nn ω)]
      exact monotoneStepSumDiscrepancy_le hφ h0 h1 n (fun k ↦ (ω k).1) π)
  have hEZ'_le_10R : ∫ ω, Z' ω ∂P₀ ≤ 10 * R := by
    have hT12_int : Integrable (fun ω ↦ T₁ ω + T₂ ω) P₀ := hT₁_int.1.add hT₂_int.1
    have hT123_int : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω) P₀ := hT12_int.add hT₃_int.1
    have hT1234_int : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω) P₀ :=
      hT123_int.add hT₄_int.1
    have hmono_int := integral_mono_ae hZ'_int hT1234_int
      ((ae_all_iff.mpr haf).mono fun ω hω ↦
        monotoneStepSumDiscrepancy_le_excursionDecomp hφ h0 h1 π hM_pos x₀ hω)
    rw [integral_add hT123_int hT₄_int.1, integral_add hT12_int hT₃_int.1,
      integral_add hT₁_int.1 hT₂_int.1] at hmono_int
    have hκρ_abs : 80000 * κ_ρ ≤ R :=
      (by rw [hκ₀_eq]; linarith : 80000 * κ_ρ ≤ κ₀ * (κ_ρ / 5)).trans hR_ge_κρ
    have hsqrt_abs : 5000010 * √((n : ℝ) * E₂) ≤ R :=
      (by rw [hκ₀_eq]; linarith [Real.sqrt_nonneg ((n : ℝ) * E₂)] :
        5000010 * √((n : ℝ) * E₂) ≤ κ₀ * (√((n : ℝ) * E₂) / 3)).trans hR_ge_sqrt
    linarith [hT₁_int.2, hT₂_int.2, hT₃_int.2, hT₄_int.2, hR_ge_init, hR_ge_tail]
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hZ'_nn) hZ'_int (κ₀ * R)
  have hdiv := (le_div_iff₀' (mul_pos hκ₀_pos hR_pos)).mpr (hmk.trans hEZ'_le_10R)
  refine (measureReal_mono (fun ω hω ↦ by
    change t + κ₀ * R < Z' ω at hω; change κ₀ * R ≤ Z' ω; linarith)).trans (hdiv.trans ?_)
  rw [div_le_div_iff₀ (mul_pos hκ₀_pos hR_pos) zero_lt_two, hκ₀_eq]; linarith

private lemma talagrand_excursionBlock_lo_exp_le {n_r M_r E₁ E₂ ρ_o t τ_cut : ℝ}
    (hn_pos : 0 < n_r) (hM_pos : 0 < M_r) (hE1_pos : 0 < E₁) (hE2_pos : 0 < E₂)
    (hρ_gt1 : 1 < ρ_o) (ht : 0 < t) (hlog_n_pos : 0 < Real.log n_r)
    (hE1_le_ρ : E₁ ≤ ρ_o) (hME1_le_4n : M_r * E₁ ≤ 4 * n_r)
    (hτ_pos : 0 < τ_cut) (hτ_le : τ_cut ≤ 8 * ρ_o * Real.log n_r) :
    let a := min (t ^ 2 / (n_r * E₂)) (t / (ρ_o ^ 3 * Real.log n_r))
    let x := (1 / 20000000 : ℝ) * (E₁ * a)
    let u₂ := t / 10
    Real.exp (-((u₂ / 2) ^ 2 / (7200 * (M_r * E₂) + 3060 * τ_cut * (u₂ / 2)))) ≤
      Real.exp (-x) := by
  intro a x u₂
  have hρ_pos : 0 < ρ_o := lt_trans zero_lt_one hρ_gt1
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have hx_nn : 0 ≤ x := by positivity
  have hE1a_le_sq : E₁ * a ≤ E₁ * t ^ 2 / (n_r * E₂) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hE1_pos.le).trans_eq (by ring)
  have hE1a_le_lin : E₁ * a ≤ E₁ * t / (ρ_o ^ 3 * Real.log n_r) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hE1_pos.le).trans_eq (by ring)
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [le_div_iff₀ (by positivity), show u₂ / 2 = t / 20 by dsimp only [u₂]; ring]
  have hx_t2 : x * (7200 * (M_r * E₂)) ≤ (3 / 4 : ℝ) * (t / 20) ^ 2 := by
    have h1' : x * (n_r * E₂) ≤ (1 / 20000000 : ℝ) * (E₁ * t ^ 2) := by
      have := mul_le_mul_of_nonneg_right hE1a_le_sq (mul_nonneg hn_pos.le hE2_pos.le)
      rw [div_mul_cancel₀ _ (mul_pos hn_pos hE2_pos).ne'] at this; dsimp only [x]; linarith
    have h2' : x * (7200 * (M_r * E₂)) * n_r ≤
        (1 / 20000000 : ℝ) * (7200 * t ^ 2 * (M_r * E₁)) := by
      calc x * (7200 * (M_r * E₂)) * n_r = 7200 * M_r * (x * (n_r * E₂)) := by ring
        _ ≤ 7200 * M_r * ((1 / 20000000 : ℝ) * (E₁ * t ^ 2)) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = (1 / 20000000 : ℝ) * (7200 * t ^ 2 * (M_r * E₁)) := by ring
    have h3' : (1 / 20000000 : ℝ) * (7200 * t ^ 2 * (M_r * E₁)) ≤
        ((3 / 4 : ℝ) * (t / 20) ^ 2) * n_r := by
      calc (1 / 20000000 : ℝ) * (7200 * t ^ 2 * (M_r * E₁)) ≤
            (1 / 20000000 : ℝ) * (7200 * t ^ 2 * (4 * n_r)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hME1_le_4n (by positivity))
                (by norm_num)
        _ = ((1 / 20000000 : ℝ) * 7200 * 4 * t ^ 2) * n_r := by ring
        _ ≤ ((3 / 4 : ℝ) * (t / 20) ^ 2) * n_r :=
              mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg t]) hn_pos.le
    exact le_of_mul_le_mul_right (h2'.trans h3') hn_pos
  have hx_t1 : x * (3060 * τ_cut * (t / 20)) ≤ (1 / 4 : ℝ) * (t / 20) ^ 2 := by
    have h1' : x * (ρ_o ^ 3 * Real.log n_r) ≤ (1 / 20000000 : ℝ) * (E₁ * t) := by
      have := mul_le_mul_of_nonneg_right hE1a_le_lin
        (mul_nonneg (pow_nonneg hρ_pos.le 3) hlog_n_pos.le)
      rw [div_mul_cancel₀ _ (mul_pos (pow_pos hρ_pos 3) hlog_n_pos).ne'] at this
      dsimp only [x]; linarith
    have h2' : E₁ * (ρ_o * Real.log n_r) ≤ ρ_o ^ 3 * Real.log n_r := by
      have hρ2 : ρ_o ^ 2 ≤ ρ_o ^ 3 := by nlinarith [hρ_gt1, sq_nonneg ρ_o]
      calc E₁ * (ρ_o * Real.log n_r) ≤ ρ_o * (ρ_o * Real.log n_r) :=
            mul_le_mul_of_nonneg_right hE1_le_ρ (by positivity)
        _ = ρ_o ^ 2 * Real.log n_r := by ring
        _ ≤ ρ_o ^ 3 * Real.log n_r := mul_le_mul_of_nonneg_right hρ2 hlog_n_pos.le
    have h3' : x * (E₁ * (ρ_o * Real.log n_r)) ≤ (1 / 20000000 : ℝ) * (E₁ * t) :=
      (mul_le_mul_of_nonneg_left h2' hx_nn).trans h1'
    have h4' : x * (ρ_o * Real.log n_r) ≤ (1 / 20000000 : ℝ) * t :=
      le_of_mul_le_mul_left (by linarith [show E₁ * (x * (ρ_o * Real.log n_r)) =
        x * (E₁ * (ρ_o * Real.log n_r)) by ring, show E₁ * ((1 / 20000000 : ℝ) * t) =
        (1 / 20000000 : ℝ) * (E₁ * t) by ring]) hE1_pos
    calc x * (3060 * τ_cut * (t / 20)) ≤ x * (3060 * (8 * ρ_o * Real.log n_r) * (t / 20)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (by positivity)) hx_nn
      _ = 1224 * (x * (ρ_o * Real.log n_r)) * t := by ring
      _ ≤ 1224 * ((1 / 20000000 : ℝ) * t) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4' (by norm_num)) ht.le
      _ ≤ (1 / 4 : ℝ) * (t / 20) ^ 2 := by nlinarith only [sq_nonneg t]
  linarith

private lemma talagrand_large_t_tail_le_fifty_mul {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C}
    {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ}
    {lam : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam)
    {n : ℕ} (hn2 : 2 ≤ n) {κ_ρ : ℝ}
    (hκ_gt : (5 / 4 : ℝ) * √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ)
    {t : ℝ} (ht : 0 < t) (htn : t < (n : ℝ))
    (ht_large : 20 * regenOrliczMax κ hC δ hδ1 Ψ hmin π ≤ t)
    (_hE1_le_2n : ∫ ω, regenCycleReal ω ∂splitAtomLaw κ hC δ hδ1 Ψ hmin ≤ 2 * (n : ℝ))
    (_hp_half : (splitInitLaw κ hC δ hδ1 Ψ hmin π).real
      {ω | t + talagrandConst * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam talagrandConst n κ_ρ <
        monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤ 1 / 2) :
    let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
    let P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
    let κ₀ := talagrandConst
    let E₁ := ∫ ω, regenCycleReal ω ∂Pa
    let E₂ := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
    let ρ_o := regenOrliczMax κ hC δ hδ1 Ψ hmin π
    P₀.real {ω | t + κ₀ * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ <
      monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤
      50 * Real.exp (-((1 / 20000000 : ℝ) * (E₁ *
        min (t ^ 2 / ((n : ℝ) * E₂)) (t / (ρ_o ^ 3 * Real.log (n : ℝ)))))) := by
  intro Pa P₀ κ₀ E₁ E₂ ρ_o
  have _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  have _ := isProbabilityMeasure_nummelinLiftMeasure π hC hmin.eps_nonneg hδ1
  set E₀ := ∫ ω, regenCycleReal ω ∂P₀
  set κLam := regenKappaLambda κ hC δ hδ1 Ψ hmin lam
  set R := regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ
  have hκ₀_eq : κ₀ = 20000000000 := rfl
  obtain ⟨hE1_ge1, hE2_ge1, _, hρ_gt1, _, hE1_le_ρ, hmπ, hnπ, _, _⟩ :=
    stationary_regen_moments hinv hreg
  have hE1_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one hE1_ge1
  have hE2_pos : 0 < E₂ := lt_of_lt_of_le zero_lt_one hE2_ge1
  have hE0_nn : 0 ≤ E₀ := integral_nonneg regenCycleReal_nonneg
  have hρ_pos : 0 < ρ_o := lt_trans zero_lt_one hρ_gt1
  have hσ_pos : 0 < √E₂ := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hE2_ge1)
  have hκ_ρ_pos : 0 < κ_ρ := lt_trans (by positivity) hκ_gt
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hn_ge2)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  have hL_ge : (1 / 5 : ℝ) ≤ Real.log (κ_ρ / √E₂) :=
    one_fifth_le_log_five_fourths.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hσ_pos).mpr (by linarith)))
  have hR_ge_sqrt : κ₀ * (√((n : ℝ) * E₂) / 3) ≤ R := by
    dsimp only [R]; rw [regenRademacherBound_def]; have := hreg.2.2.2.2
    have h5' : √((n : ℝ) * E₂) / 3 ≤ √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) := by
      calc √((n : ℝ) * E₂) / 3 = √((1 / 9 : ℝ) * ((n : ℝ) * E₂)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 9), show √(1 / 9 : ℝ) = 1 / 3 by
              rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
        _ ≤ √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂)) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_pos hn_pos hE2_pos])
    nlinarith [show 0 ≤ 2 * (E₁ + E₀) by positivity,
      show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂)) by positivity,
      show 0 ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by positivity]
  set M : ℕ := ⌈2 * (n : ℝ) / E₁⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_le_3n : (M : ℝ) ≤ 3 * (n : ℝ) := by
    have hceil : (M : ℝ) ≤ 2 * (n : ℝ) / E₁ + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) / E₁)).le
    have hdiv : 2 * (n : ℝ) / E₁ ≤ 2 * (n : ℝ) := div_le_self (by positivity) hE1_ge1
    linarith
  have hME1_le_4n : (M : ℝ) * E₁ ≤ 4 * (n : ℝ) := by
    have hceil : (M : ℝ) ≤ 2 * (n : ℝ) / E₁ + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) / E₁)).le
    have h1' : (M : ℝ) * E₁ ≤ (2 * (n : ℝ) / E₁ + 1) * E₁ :=
      mul_le_mul_of_nonneg_right hceil hE1_pos.le
    rw [add_mul, div_mul_cancel₀ _ hE1_pos.ne', one_mul] at h1'; linarith
  have hME2_le : √((M : ℝ) * E₂) ≤ 2 * √((n : ℝ) * E₂) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (hM_le_3n.trans (show 3 * (n : ℝ) ≤ 4 * (n : ℝ) by linarith)) hE2_pos.le)).trans_eq (by
      rw [show (4 : ℝ) * (n : ℝ) * E₂ = (4 : ℝ) * ((n : ℝ) * E₂) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
  have hspare_sqrt : 9000 * √((M : ℝ) * E₂) ≤ κ₀ * R :=
    (by linarith : 9000 * √((M : ℝ) * E₂) ≤ 18000 * √((n : ℝ) * E₂)).trans
      ((by rw [hκ₀_eq]; nlinarith only [Real.sqrt_nonneg ((n : ℝ) * E₂)] :
        18000 * √((n : ℝ) * E₂) ≤ κ₀ * (κ₀ * (√((n : ℝ) * E₂) / 3))).trans
          (mul_le_mul_of_nonneg_left hR_ge_sqrt (by rw [hκ₀_eq]; norm_num)))
  have _ : Nonempty E := π.nonempty_of_neZero
  set x₀ : E := Classical.arbitrary E
  obtain ⟨hP_ex, hE2_ex, hMem_ex, hB_law_nat, hB_ind_nat⟩ :=
    excursionPath_pushforward_props hinv hreg x₀
  have hinit_fin := splitInitLaw_splitRegenTime_ne_top_of_invariant hinv hreg
  have haf := ae_splitVisit_ne_top_of_splitRegenTime_ne_top hreg.2.2.1 hinit_fin
  let B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool) :=
    fun k ω ↦ excursionPath x₀ (nummelinPostRegen k.1 ω)
  let B' : Fin (M + 1) → (ℕ → E × Bool) → (ℕ → E × Bool) :=
    fun k ω ↦ excursionPath x₀ (nummelinPostRegen k.1 ω)
  have hBm (k : Fin M) : Measurable (B k) :=
    (measurable_excursionPath x₀).comp (measurable_nummelinPostRegen k.1)
  have hB'm (k : Fin (M + 1)) : Measurable (B' k) :=
    (measurable_excursionPath x₀).comp (measurable_nummelinPostRegen k.1)
  have hB_law (k : Fin M) : P₀.map (B k) = Pa.map (excursionPath x₀) := hB_law_nat k.1
  have hB'_law (k : Fin (M + 1)) : P₀.map (B' k) = Pa.map (excursionPath x₀) := hB_law_nat k.1
  have hB_ind : iIndepFun B P₀ := hB_ind_nat.precomp Fin.val_injective
  have hcenter (q : ι) :
      ∫ b, regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b ∂Pa.map (excursionPath x₀) = 0 :=
    integral_excursion_regenInitSum_centered_eq_zero x₀ hinv hreg (hφ q) (h0 q) (h1 q)
  set a := min (t ^ 2 / ((n : ℝ) * E₂)) (t / (ρ_o ^ 3 * Real.log (n : ℝ)))
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  set x := (1 / 20000000 : ℝ) * (E₁ * a)
  have hx_nn : 0 ≤ x := by positivity
  have hE1a_le_sq : E₁ * a ≤ E₁ * t ^ 2 / ((n : ℝ) * E₂) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hE1_pos.le).trans_eq (by ring)
  have hE1a_le_lin : E₁ * a ≤ E₁ * t / (ρ_o ^ 3 * Real.log (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hE1_pos.le).trans_eq (by ring)
  have hE1a_le_tρ : E₁ * a ≤ 2 * (t / ρ_o) := by
    have hden : (1 / 2 : ℝ) * ρ_o ^ 2 ≤ ρ_o ^ 3 * Real.log (n : ℝ) := by
      have h1' : (1 / 2 : ℝ) ≤ ρ_o * Real.log (n : ℝ) := by nlinarith
      calc (1 / 2 : ℝ) * ρ_o ^ 2 = ρ_o ^ 2 * (1 / 2 : ℝ) := by ring
        _ ≤ ρ_o ^ 2 * (ρ_o * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h1' (sq_nonneg ρ_o)
        _ = ρ_o ^ 3 * Real.log (n : ℝ) := by ring
    calc E₁ * a ≤ E₁ * t / (ρ_o ^ 3 * Real.log (n : ℝ)) := hE1a_le_lin
      _ ≤ ρ_o * t / (ρ_o ^ 3 * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE1_le_ρ ht.le) (by positivity)
      _ ≤ ρ_o * t / ((1 / 2 : ℝ) * ρ_o ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * (t / ρ_o) := by field_simp [hρ_pos.ne']
  let g : ι → E → ℝ := fun q y ↦ φ q y - ∫ z, φ q z ∂π
  let T₁ : (ℕ → E × Bool) → ℝ := regenCycleReal
  let T₂ : (ℕ → E × Bool) → ℝ := maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B
  let T₃ : (ℕ → E × Bool) → ℝ := fun ω ↦
    (Finset.univ : Finset (Fin (M + 1))).sup' Finset.univ_nonempty fun k ↦ regenCycleReal (B' k ω)
  let T₄ : (ℕ → E × Bool) → ℝ := fun ω ↦ if M < regenBlockCount 1 n ω then (n : ℝ) else 0
  set u₁ : ℝ := t / 5
  set u₂ : ℝ := t / 10
  have hu₁_pos : 0 < u₁ := by positivity
  have hu₂_pos : 0 < u₂ := by positivity
  have hsub_4 : {ω | t + κ₀ * R < monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ⊆
      {ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} ∪ {ω | u₁ < T₁ ω} ∪
      {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω} ∪
      {ω | u₁ < T₃ ω} ∪ {ω | u₁ < T₄ ω} := by
    intro ω hω
    by_cases hvis : ∀ k, splitVisit k ω ≠ ⊤
    · have hd := monotoneStepSumDiscrepancy_le_excursionDecomp (n := n) hφ h0 h1 π hM_pos x₀ hvis
      change t + κ₀ * R < monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π at hω
      by_cases h1' : u₁ < T₁ ω
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1')))
      · by_cases h2' : u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω
        · exact Or.inl (Or.inl (Or.inr h2'))
        · by_cases h3' : u₁ < T₃ ω
          · exact Or.inl (Or.inr h3')
          · refine Or.inr ?_; change u₁ < T₄ ω; push Not at h1' h2' h3'
            dsimp only [u₁, u₂] at h1' h2' h3' ⊢; linarith
    · exact Or.inl (Or.inl (Or.inl (Or.inl hvis)))
  have hp0 : P₀.real {ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_all_iff.mpr haf)]; simp
  have hp1 : P₀.real {ω | u₁ < T₁ ω} ≤ 2 * Real.exp (-x) := by
    refine (measureReal_rcr_gt_le_of_orlicz hmπ hnπ hu₁_pos).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [neg_div]
    refine neg_le_neg ?_
    have h1' : E₁ * a ≤ 10 * (u₁ / ρ_o) := hE1a_le_tρ.trans_eq (by dsimp only [u₁]; ring)
    have hpos : 0 < u₁ / ρ_o := div_pos hu₁_pos hρ_pos
    dsimp only [x]; linarith
  have hp2 : P₀.real {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω} ≤
      (30 + Real.exp 1) * Real.exp (-x) := by
    have hblk := measureReal_excursionBlockSum_sup_gt_le hφ h0 h1 hmono hM_pos hE2_ex.1 hE2_pos
      hE2_ex.2.le hρ_gt1.le hMem_ex.1 hMem_ex.2 π hcenter B hBm hB_law hB_ind hu₂_pos
    set τ_cut := 2 * ρ_o * Real.log (2 * (M : ℝ) + 2)
    have hτ_pos : 0 < τ_cut :=
      mul_pos (by positivity)
        (Real.log_pos (by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM_pos; linarith))
    have hτ_le : τ_cut ≤ 8 * ρ_o * Real.log (n : ℝ) := by
      have hn4 : 7 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        have h8 : (8 : ℝ) ≤ (n : ℝ) ^ 3 :=
          (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ zero_le_two hn_ge2 3)
        calc 7 * (n : ℝ) ≤ 8 * (n : ℝ) := by linarith
          _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_right h8 hn_pos.le
          _ = (n : ℝ) ^ 4 := by ring
      have hlog7 : Real.log (2 * (M : ℝ) + 2) ≤ 4 * Real.log (n : ℝ) :=
        (Real.log_le_log (by positivity) (show 2 * (M : ℝ) + 2 ≤ (n : ℝ) ^ 4 by linarith)).trans_eq
          (by rw [Real.log_pow]; norm_num)
      calc τ_cut = 2 * ρ_o * Real.log (2 * (M : ℝ) + 2) := rfl
        _ ≤ 2 * ρ_o * (4 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog7 (by positivity)
        _ = 8 * ρ_o * Real.log (n : ℝ) := by ring
    have hterm_lo :
        Real.exp (-((u₂ / 2) ^ 2 / (7200 * ((M : ℝ) * E₂) + 3060 * τ_cut * (u₂ / 2)))) ≤
          Real.exp (-x) :=
      talagrand_excursionBlock_lo_exp_le hn_pos (Nat.cast_pos.mpr hM_pos) hE1_pos hE2_pos hρ_gt1
        ht hlog_n_pos hE1_le_ρ hME1_le_4n hτ_pos hτ_le
    have hterm_hi : Real.exp (1 - (u₂ / 2) / (2 * ρ_o)) ≤ Real.exp 1 * Real.exp (-x) := by
      rw [sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_nonneg 1)
      have : E₁ * a ≤ 80 * ((u₂ / 2) / (2 * ρ_o)) := hE1a_le_tρ.trans_eq (by dsimp only [u₂]; ring)
      have hpos : 0 < (u₂ / 2) / (2 * ρ_o) := by positivity
      dsimp only [x]; linarith
    refine hblk.trans ?_
    calc 30 * Real.exp (-((u₂ / 2) ^ 2 / (7200 * ((M : ℝ) * E₂) + 3060 * τ_cut * (u₂ / 2)))) +
          Real.exp (1 - (u₂ / 2) / (2 * ρ_o))
        ≤ 30 * Real.exp (-x) + Real.exp 1 * Real.exp (-x) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm_lo (by norm_num)) hterm_hi
      _ = (30 + Real.exp 1) * Real.exp (-x) := by ring
  have hp3 : P₀.real {ω | u₁ < T₃ ω} ≤ 8 * Real.exp (-x) := by
    have hsub_u : {ω | u₁ < T₃ ω} ⊆ ⋃ k : Fin (M + 1), {ω | u₁ < regenCycleReal (B' k ω)} := by
      intro ω hω
      by_contra h
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
      exact not_le_of_gt hω (Finset.sup'_le _ _ fun k _ ↦ h k)
    have hterm_k (k : Fin (M + 1)) :
        P₀.real {ω | u₁ < regenCycleReal (B' k ω)} ≤ 2 * Real.exp (-u₁ / ρ_o) := by
      rw [show P₀.real {ω | u₁ < regenCycleReal (B' k ω)} =
          (Pa.map (excursionPath x₀)).real {b | u₁ < regenCycleReal b} by
        rw [← hB'_law k, measureReal_def, measureReal_def,
          Measure.map_apply (hB'm k) (show MeasurableSet {b | u₁ < regenCycleReal b} from
            measurableSet_Ioi.preimage measurable_regenCycleReal)]; rfl]
      exact measureReal_rcr_gt_le_of_orlicz hMem_ex.1 hMem_ex.2 hu₁_pos
    have hunion : P₀.real {ω | u₁ < T₃ ω} ≤ 8 * (n : ℝ) * Real.exp (-u₁ / ρ_o) :=
      (measureReal_mono hsub_u).trans ((measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm_k k).trans (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by push_cast; linarith
          calc ((M + 1 : ℕ) : ℝ) * (2 * Real.exp (-u₁ / ρ_o)) ≤
                4 * (n : ℝ) * (2 * Real.exp (-u₁ / ρ_o)) :=
                  mul_le_mul_of_nonneg_right hM1 (by positivity)
            _ = 8 * (n : ℝ) * Real.exp (-u₁ / ρ_o) := by ring)))
    rcases le_or_gt (2 * ρ_o * Real.log (n : ℝ)) u₁ with hu_big | hu_small
    · have hlog_le : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (u₁ / ρ_o) := by
        rw [show (1 / 2 : ℝ) * (u₁ / ρ_o) = u₁ / (2 * ρ_o) by ring, le_div_iff₀ (by positivity)]
        linarith
      have hn_exp : (n : ℝ) * Real.exp (-u₁ / ρ_o) ≤ Real.exp (-(1 / 2 : ℝ) * (u₁ / ρ_o)) := by
        calc (n : ℝ) * Real.exp (-u₁ / ρ_o) = Real.exp (Real.log (n : ℝ) + -u₁ / ρ_o) := by
              rw [Real.exp_add, Real.exp_log hn_pos]
          _ ≤ Real.exp (-(1 / 2 : ℝ) * (u₁ / ρ_o)) :=
              Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      have hx_le : x ≤ (1 / 2 : ℝ) * (u₁ / ρ_o) := by
        have : E₁ * a ≤ 10 * (u₁ / ρ_o) := hE1a_le_tρ.trans_eq (by dsimp only [u₁]; ring)
        dsimp only [x]; linarith
      calc P₀.real {ω | u₁ < T₃ ω} ≤ 8 * ((n : ℝ) * Real.exp (-u₁ / ρ_o)) := by linarith
        _ ≤ 8 * Real.exp (-(1 / 2 : ℝ) * (u₁ / ρ_o)) :=
            mul_le_mul_of_nonneg_left hn_exp (by norm_num)
        _ ≤ 8 * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    · have hx_le1 : x ≤ 1 := by
        have ht_le : t ≤ 10 * ρ_o * Real.log (n : ℝ) := by dsimp only [u₁] at hu_small; linarith
        have h1' : E₁ * a ≤ 10 := hE1a_le_lin.trans
          ((div_le_div_of_nonneg_right (mul_le_mul hE1_le_ρ ht_le ht.le hρ_pos.le)
            (by positivity)).trans ((by field_simp [hρ_pos.ne', hlog_n_pos.ne'] :
              ρ_o * (10 * ρ_o * Real.log (n : ℝ)) / (ρ_o ^ 3 * Real.log (n : ℝ)) =
                10 / ρ_o).trans_le
              (div_le_self (by norm_num) hρ_gt1.le)))
        dsimp only [x]; linarith
      have h1' : (1 / 3 : ℝ) ≤ Real.exp (-x) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos x) ((Real.exp_le_exp.mpr hx_le1).trans
          (show Real.exp 1 ≤ 3 from (lt_trans Real.exp_one_lt_d9 (by norm_num)).le))
      exact measureReal_le_one.trans (by linarith)
  have hp4 : P₀.real {ω | u₁ < T₄ ω} ≤ Real.exp (-x) := by
    have hsub : {ω | u₁ < T₄ ω} ⊆ {ω | M < regenBlockCount 1 n ω} := fun ω hω ↦ by
      change u₁ < T₄ ω at hω; dsimp only [T₄] at hω; split_ifs at hω with hlt; exacts [hlt,
        by linarith]
    refine (measureReal_mono hsub).trans ((measureReal_regenBlockCount_gt_le hreg hinit_fin n).trans
      (Real.exp_le_exp.mpr ?_))
    have hsq_le_n : E₁ * t ^ 2 / ((n : ℝ) * E₂) ≤ E₁ * ((n : ℝ) / E₂) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htn.le 2) hE1_pos.le)
        (by positivity)).trans_eq (by field_simp [hn_pos.ne', hE2_pos.ne'])
    have : x ≤ (1 / 4 : ℝ) * (E₁ * a) := by dsimp only [x]; linarith [mul_pos hE1_pos ha_pos]
    linarith
  have hunion_le : P₀.real {ω | t + κ₀ * R < monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤
      P₀.real {ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} + P₀.real {ω | u₁ < T₁ ω} +
      P₀.real {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω} +
      P₀.real {ω | u₁ < T₃ ω} + P₀.real {ω | u₁ < T₄ ω} := by
    refine (measureReal_mono hsub_4).trans ?_
    linarith [measureReal_union_le (μ := P₀)
      ({ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} ∪ {ω | u₁ < T₁ ω} ∪
        {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω} ∪ {ω | u₁ < T₃ ω})
      {ω | u₁ < T₄ ω},
      measureReal_union_le (μ := P₀)
        ({ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} ∪ {ω | u₁ < T₁ ω} ∪
          {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω})
        {ω | u₁ < T₃ ω},
      measureReal_union_le (μ := P₀)
        ({ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} ∪ {ω | u₁ < T₁ ω})
        {ω | u₂ + 9000 * √((M : ℝ) * E₂) + 2 * ρ_o < T₂ ω},
      measureReal_union_le (μ := P₀) {ω | ¬ (∀ k, splitVisit k ω ≠ ⊤)} {ω | u₁ < T₁ ω}]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  calc P₀.real {ω | t + κ₀ * R < monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π}
      ≤ 0 + 2 * Real.exp (-x) + (30 + Real.exp 1) * Real.exp (-x) +
          8 * Real.exp (-x) + Real.exp (-x) := by linarith
    _ ≤ 50 * Real.exp (-x) := by nlinarith only [he1, hexp_pos]

/-- **Regenerative Excursion Talagrand Concentration Inequality**:
for any stationary regenerating Markov chain `(κ, π)` satisfying `κ.Invariant π` and
`IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam`, any countable linearly ordered monotone
`[0, 1]`-valued family `φ : ι → E → ℝ`, any `n : ℕ`, any `κ_ρ > √(∫ ω, regenCycleReal ω ^ 2 ∂Pa)`,
and any `t > 0`, the unnormalized empirical discrepancy `monotoneStepSumDiscrepancy φ n · π`
concentrates above `t + talagrandConst * regenRademacherBound ...` with sub-Gaussian /
sub-exponential rate controlled by `min (t^2 / (n E₂)) (t / (ρ_o^3 log n))`. -/
theorem monotoneStepSumDiscrepancy_talagrand_tail {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C}
    {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E} {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ}
    {lam : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam)
    (n : ℕ) {κ_ρ : ℝ}
    (hκ_ρ : √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ)
    {t : ℝ} (ht : 0 < t) :
    let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
    let κ₀ := talagrandConst
    (markovChainLaw π κ).real
      {Y | t + κ₀ * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ <
        monotoneStepSumDiscrepancy φ n Y π} ≤
      Real.exp (-(∫ ω, regenCycleReal ω ∂Pa) / κ₀ *
        min (t ^ 2 / ((n : ℝ) * ∫ ω, regenCycleReal ω ^ 2 ∂Pa))
          (t / (regenOrliczMax κ hC δ hδ1 Ψ hmin π ^ 3 * Real.log (n : ℝ)))) := by
  intro Pa κ₀
  have _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  have _ := isProbabilityMeasure_nummelinLiftMeasure π hC hmin.eps_nonneg hδ1
  set P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π
  set E₁ := ∫ ω, regenCycleReal ω ∂Pa
  set E₂ := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
  set E₀ := ∫ ω, regenCycleReal ω ∂P₀
  set ρ_o := regenOrliczMax κ hC δ hδ1 Ψ hmin π
  set κLam := regenKappaLambda κ hC δ hδ1 Ψ hmin lam
  set R := regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ
  have hκ₀_eq : κ₀ = 20000000000 := rfl
  have hκ₀_pos : 0 < κ₀ := by rw [hκ₀_eq]; norm_num
  obtain ⟨hE1_ge1, hE2_ge1, hcs, hρ_gt1, _, _, _, _, _, _⟩ := stationary_regen_moments hinv hreg
  have hE1_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one hE1_ge1
  have hE2_pos : 0 < E₂ := lt_of_lt_of_le zero_lt_one hE2_ge1
  have hE0_nn : 0 ≤ E₀ := integral_nonneg regenCycleReal_nonneg
  have hρ_pos : 0 < ρ_o := lt_trans zero_lt_one hρ_gt1
  have hσ_pos : 0 < √E₂ := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hE2_ge1)
  have hκ_ρ_pos : 0 < κ_ρ := lt_trans hσ_pos hκ_ρ
  have hL_nn : 0 ≤ Real.log (κ_ρ / √E₂) := Real.log_nonneg ((one_le_div hσ_pos).mpr hκ_ρ.le)
  have hR_pos : 0 < R := by
    dsimp only [R]; rw [regenRademacherBound_def]; have := hreg.2.2.2.2
    linarith [show 0 < 2 * (E₁ + E₀) by positivity,
      show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂) +
        √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) by positivity,
      show 0 ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by positivity]
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hlog0 : Real.log (n : ℝ) = 0 := by interval_cases n <;> simp
    rw [show min (t ^ 2 / ((n : ℝ) * E₂)) (t / (ρ_o ^ 3 * Real.log (n : ℝ))) = 0 by
      rw [hlog0, mul_zero, div_zero]; exact min_eq_right (by positivity), mul_zero, Real.exp_zero]
    exact measureReal_le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hproj_m : Measurable (fun ω : ℕ → E × Bool ↦ fun k ↦ (ω k).1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  rw [← markovChainLaw_nummelinSplitKernel_map_fst κ hC hδ1 hmin π,
    measureReal_def, show (Measure.map (fun ω k ↦ (ω k).1)
        (markovChainLaw (nummelinLiftMeasure π hC δ) (nummelinSplitKernel κ hC δ Ψ hmin)))
        {Y | t + κ₀ * R < monotoneStepSumDiscrepancy φ n Y π} =
      (markovChainLaw (nummelinLiftMeasure π hC δ) (nummelinSplitKernel κ hC δ Ψ hmin))
        ((fun ω k ↦ (ω k).1) ⁻¹' {Y | t + κ₀ * R < monotoneStepSumDiscrepancy φ n Y π}) from
      Measure.map_apply hproj_m
        (measurableSet_Ioi.preimage (measurable_monotoneStepSumDiscrepancy hφ n π)),
    ← measureReal_def]
  rcases le_or_gt κ_ρ ((5 / 4 : ℝ) * √E₂) with hκ_le | hκ_gt
  · have hsc := regenRademacherBound_shortCircuit hreg hκ_ρ hκ_le
    have hR_ge_sc : (n : ℝ) * (1 / 500 : ℝ) ≤ R := by
      dsimp only [R]; rw [regenRademacherBound_def]
      linarith [show 0 ≤ 2 * (E₁ + E₀) by positivity,
        show 0 ≤ κ₀ * (κ_ρ * Real.log (κ_ρ / √E₂) +
          √((n : ℝ) * E₂ * Real.log (κ_ρ / √E₂))) by positivity,
        show (n : ℝ) * (1 / 500 : ℝ) ≤ (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * κLam by
          nlinarith [mul_le_mul_of_nonneg_left hsc hn_pos.le]]
    have hemp : (fun ω : ℕ → E × Bool ↦ fun k ↦ (ω k).1) ⁻¹'
        {Y | t + κ₀ * R < monotoneStepSumDiscrepancy φ n Y π} = ∅ := by
      ext ω; simp only [Set.mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have := monotoneStepSumDiscrepancy_le hφ h0 h1 n (fun k ↦ (ω k).1) π
      rw [hκ₀_eq] at *; linarith
    rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
  have hp_half := talagrand_prob_le_half hφ h0 h1 hmono hinv hreg hn2 hκ_gt ht
  set a := min (t ^ 2 / ((n : ℝ) * E₂)) (t / (ρ_o ^ 3 * Real.log (n : ℝ)))
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  set x := (1 / 20000000 : ℝ) * (E₁ * a)
  have hx_nn : 0 ≤ x := by positivity
  suffices hp_mul : P₀.real {ω | t + κ₀ * R <
      monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤ 50 * Real.exp (-x) by
    refine (prob_le_exp_of_le_half_and_mul_exp hp_half hx_nn hp_mul).trans (Real.exp_le_exp.mpr ?_)
    have h1' : -x / 1000 = -(1 / 20000000000 : ℝ) * E₁ * a := by dsimp only [x]; ring
    rw [h1', hκ₀_eq]; nlinarith [mul_pos hE1_pos ha_pos]
  rcases le_or_gt (n : ℝ) t with hnt | htn
  · have hemp : {ω : ℕ → E × Bool | t + κ₀ * R <
        monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [monotoneStepSumDiscrepancy_le hφ h0 h1 n (fun k ↦ (ω k).1) π,
        mul_pos hκ₀_pos hR_pos]
    rw [hemp, measureReal_empty]; positivity
  have hsmall_x (hx1 : x ≤ 1) :
      P₀.real {ω | t + κ₀ * R < monotoneStepSumDiscrepancy φ n (fun k ↦ (ω k).1) π} ≤
        50 * Real.exp (-x) := by
    have h1' : (1 / 3 : ℝ) ≤ Real.exp (-x) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos x) ((Real.exp_le_exp.mpr hx1).trans
        (show Real.exp 1 ≤ 3 from (lt_trans Real.exp_one_lt_d9 (by norm_num)).le))
    exact hp_half.trans (by linarith)
  rcases lt_or_ge t (20 * ρ_o) with ht_small | ht_large
  · refine hsmall_x ?_
    have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hn2))
    have hden : (1 / 2 : ℝ) * ρ_o ^ 2 ≤ ρ_o ^ 3 * Real.log (n : ℝ) := by
      have h1' : (1 / 2 : ℝ) ≤ ρ_o * Real.log (n : ℝ) := by nlinarith
      calc (1 / 2 : ℝ) * ρ_o ^ 2 = ρ_o ^ 2 * (1 / 2 : ℝ) := by ring
        _ ≤ ρ_o ^ 2 * (ρ_o * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h1' (sq_nonneg ρ_o)
        _ = ρ_o ^ 3 * Real.log (n : ℝ) := by ring
    have hE1_le_ρ : E₁ ≤ ρ_o := (stationary_regen_moments hinv hreg).2.2.2.2.2.1
    have h1' : E₁ * a ≤ 40 := by
      calc E₁ * a ≤ E₁ * t / (ρ_o ^ 3 * Real.log (n : ℝ)) :=
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hE1_pos.le).trans_eq (by ring)
        _ ≤ ρ_o * (20 * ρ_o) / ((1 / 2 : ℝ) * ρ_o ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul hE1_le_ρ ht_small.le ht.le hρ_pos.le)
              (by positivity) hden
        _ = 40 := by field_simp [hρ_pos.ne']; ring
    dsimp only [x]; linarith
  rcases le_or_gt E₁ (2 * (n : ℝ)) with hE1_le_2n | hE1_gt_2n
  · exact talagrand_large_t_tail_le_fifty_mul hφ h0 h1 hmono hinv hreg hn2 hκ_gt ht htn
      ht_large hE1_le_2n hp_half
  · refine hsmall_x ?_
    have h1' : E₁ * a ≤ 1 := by
      have ht2 : t ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ ht.le htn.le 2
      have h2n : 2 * (n : ℝ) * E₁ ≤ E₁ ^ 2 :=
        (mul_le_mul_of_nonneg_right hE1_gt_2n.le hE1_pos.le).trans_eq (sq E₁).symm
      have hE1n : E₁ * (n : ℝ) ≤ E₂ := by linarith [show E₁ ^ 2 ≤ E₂ from hcs]
      have hsq : E₁ * t ^ 2 ≤ (n : ℝ) * E₂ :=
        (mul_le_mul_of_nonneg_left ht2 hE1_pos.le).trans
          ((show E₁ * (n : ℝ) ^ 2 = (n : ℝ) * (E₁ * (n : ℝ)) by ring).trans_le
            (mul_le_mul_of_nonneg_left hE1n hn_pos.le))
      calc E₁ * a ≤ E₁ * t ^ 2 / ((n : ℝ) * E₂) :=
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hE1_pos.le).trans_eq (by ring)
        _ ≤ 1 := (div_le_one (by positivity)).mpr hsq
    dsimp only [x]; linarith

/-- Specialization of `monotoneStepSumDiscrepancy_talagrand_tail` to the rational half-interval
discrepancy `ratHalfIntervalSumDiscrepancy` on `ℝ`. -/
theorem ratHalfIntervalSumDiscrepancy_talagrand_tail {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {C : Set ℝ} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure ℝ}
    {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
    {π : Measure ℝ} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam)
    (n : ℕ) {κ_ρ : ℝ}
    (hκ_ρ : √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ)
    {t : ℝ} (ht : 0 < t) :
    let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
    let κ₀ := talagrandConst
    (markovChainLaw π κ).real
      {Y | t + κ₀ * regenRademacherBound κ hC δ hδ1 Ψ hmin π lam κ₀ n κ_ρ <
        ratHalfIntervalSumDiscrepancy n Y π} ≤
      Real.exp (-(∫ ω, regenCycleReal ω ∂Pa) / κ₀ *
        min (t ^ 2 / ((n : ℝ) * ∫ ω, regenCycleReal ω ^ 2 ∂Pa))
          (t / (regenOrliczMax κ hC δ hδ1 Ψ hmin π ^ 3 * Real.log (n : ℝ)))) :=
  monotoneStepSumDiscrepancy_talagrand_tail
    (φ := fun q : UnitRat ↦ halfIntervalInd (q.1 : ℝ))
    (fun q ↦ measurable_halfIntervalInd (q.1 : ℝ))
    (fun q x ↦ halfIntervalInd_nonneg (q.1 : ℝ) x)
    (fun q x ↦ halfIntervalInd_le_one (q.1 : ℝ) x)
    (fun q₁ q₂ hq x ↦ by
      simp only [halfIntervalInd_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (lt_of_lt_of_le h1 (Rat.cast_le.mpr hq))).elim
      · exact zero_le_one
      · exact le_rfl)
    hinv hreg n hκ_ρ ht

end Papers.arxiv_2607_12369
