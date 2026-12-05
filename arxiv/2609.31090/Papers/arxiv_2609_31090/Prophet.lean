module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.ProphetUpper
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Moment-Based Prophet Inequalities and Multi-Selection Impossibility

This module completes Section 7 (`sections/prophet.tex`) of `arXiv:2609.31090v3` under standard
Lean axioms, proving the tight `Θ(1 / log m)` bounds for fixed-rank moment-based prophet
inequalities and the matching `r b_r / log m` multi-selection impossibility.

## Main declarations

* `Papers.arxiv_2609_31090.prophet_tight_bounds_explicit`,
  `Papers.arxiv_2609_31090.prophet_tight_bounds`: tight asymptotic bounds
  `a_r / log m ≤ momentProphetRatio m r ≤ b_r / log m` for every `r ≥ 1` and `m ≥ m_0(r)`.
* `Papers.arxiv_2609_31090.selectToStopRule`,
  `Papers.arxiv_2609_31090.onlineStoppedRewardOn_selectToStopRule`,
  `Papers.arxiv_2609_31090.prophet_r_selection`: behavioral single-choice simulation of an
  online `r`-selection rule achieving exact `1 / r` expected reward pointwise, and the resulting
  `(r * b_r / log m)` multi-selection impossibility.

## Source correspondence

* `sections/prophet.tex` and `figures/prophet_hard_instances.tex` in `arXiv:2609.31090v3`.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Tight Logarithmic Prophet Bounds -/

private lemma zero_isMomentProphetGuarantee (m r : ℕ) :
    IsMomentProphetGuarantee m r 0 := by
  rw [isMomentProphetGuarantee_iff]
  refine ⟨le_rfl, fun _ ↦ ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
    fun ψ hψ ↦ ?_⟩
  have hadm := isAdmissibleProductInstance_iff.mp hψ
  have _ : IsProbabilityMeasure (Measure.pi ψ) := hψ.isProbabilityMeasure_pi
  rw [zero_mul, momentStoppedReward_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_pi (fun i ↦ (hadm i).1)] with z hz
  rw [onlineStoppedRewardOn_apply]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg _ z t)

/-- Tight logarithmic bounds for the moment-based `(m, r)`-prophet ratio
with explicit upper-bound constant `prophetUpperConst r` and minimum horizon
`prophetMinHorizon r`. -/
theorem prophet_tight_bounds_explicit {r : ℕ} (hr : 1 ≤ r) :
    ∃ a_r > (0 : ℝ), ∀ m ≥ prophetMinHorizon r,
      a_r / Real.log (m : ℝ) ≤ momentProphetRatio m r ∧
        momentProphetRatio m r ≤ prophetUpperConst r / Real.log (m : ℝ) := by
  refine ⟨Real.log 2 / 16, div_pos (Real.log_pos (by norm_num)) (by norm_num), fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_right r 2).trans ((max_le_prophetMinHorizon r).trans hm)
  have hrm : r ≤ m := (le_max_left r 2).trans ((max_le_prophetMinHorizon r).trans hm)
  have hm_4N : 4 * (prophetBlockBase r) ^ 2 ≤ m := (four_mul_sq_le_prophetMinHorizon r).trans hm
  have hmono_ratio : momentProphetRatio m 1 ≤ momentProphetRatio m r := by
    rw [momentProphetRatio_apply, momentProphetRatio_apply]
    refine csSup_le_csSup (bddAbove_isMomentProphetGuarantee hr hrm)
      ⟨0, zero_isMomentProphetGuarantee m 1⟩ fun α hα ↦ ?_
    rw [Set.mem_ofPred_eq, isMomentProphetGuarantee_iff] at hα ⊢
    rcases hα with ⟨hα0, pol, hpol⟩
    refine ⟨hα0, pol, fun ψ hψ ↦ ?_⟩
    have hbm_le : orderStatBenchmark r ψ ≤ orderStatBenchmark 1 ψ := by
      rw [orderStatBenchmark_apply, orderStatBenchmark_apply]
      exact integral_mono (integrable_decreasingOrderStat_pi hr hrm hψ)
        (integrable_decreasingOrderStat_pi le_rfl (hr.trans hrm) hψ)
        (fun z ↦ decreasingOrderStat_anti_rank le_rfl hr hrm z)
    exact (mul_le_mul_of_nonneg_left hbm_le hα0).trans (hpol ψ hψ)
  have hlow : (Real.log 2 / 16) / Real.log (m : ℝ) ≤ momentProphetRatio m r :=
    (prophet_log_lowerbound_explicit hm2).trans hmono_ratio
  have hup : momentProphetRatio m r ≤ prophetUpperConst r / Real.log (m : ℝ) := by
    rw [momentProphetRatio_apply]
    refine csSup_le ⟨0, zero_isMomentProphetGuarantee m r⟩ fun α hα ↦ ?_
    rw [Set.mem_ofPred_eq, isMomentProphetGuarantee_iff] at hα
    rcases hα with ⟨_, pol, hpol⟩
    obtain ⟨ψ, hψ, hbm_pos, hrew⟩ := prophet_upper_witness hr hm_4N pol
    exact (mul_le_mul_iff_left₀ hbm_pos).mp ((hpol ψ hψ).trans hrew)
  exact ⟨hlow, hup⟩

/-- Tight logarithmic bounds for the moment-based `(m, r)`-prophet ratio. -/
theorem prophet_tight_bounds {r : ℕ} (hr : 1 ≤ r) :
    ∃ a_r > (0 : ℝ), ∃ b_r > (0 : ℝ), ∃ m_0 ≥ max r 2,
      ∀ m ≥ m_0,
        a_r / Real.log (m : ℝ) ≤ momentProphetRatio m r ∧
          momentProphetRatio m r ≤ b_r / Real.log (m : ℝ) := by
  obtain ⟨a_r, ha_r, hbound⟩ := prophet_tight_bounds_explicit hr
  exact ⟨a_r, ha_r, prophetUpperConst r, prophetUpperConst_pos r,
    prophetMinHorizon r, max_le_prophetMinHorizon r, hbound⟩

/-! ### Multi-Selection Reduction and Impossibility -/

private def hInit {t : ℕ} (h : Fin (t + 1) → ℝ) : Fin t → ℝ :=
  fun s ↦ h ⟨s.1, by omega⟩

private def countTrue {k : ℕ} (b : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun s : Fin k ↦ b s = true)).card

private def truncPathProb {m r : ℕ} (π : OnlineMultiSelectRule m r) (k : ℕ) (hk : k ≤ m)
    (h : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ s : Fin k,
    let ps := π.selectProb ⟨s.1, by omega⟩ (fun u : Fin (s.1 + 1) ↦ h ⟨u.1, by omega⟩)
      (fun u : Fin s.1 ↦ b ⟨u.1, by omega⟩)
    if b s then ps else 1 - ps

private lemma truncPathProb_nonneg {m r : ℕ} (π : OnlineMultiSelectRule m r) {k : ℕ} (hk : k ≤ m)
    (h : Fin k → ℝ) (b : Fin k → Bool) : 0 ≤ truncPathProb π k hk h b := by
  refine Finset.prod_nonneg fun s _ ↦ ?_
  have hmem := π.selectProb_mem_Icc ⟨s.1, by omega⟩ (fun u : Fin (s.1 + 1) ↦ h ⟨u.1, by omega⟩)
    (fun u : Fin s.1 ↦ b ⟨u.1, by omega⟩)
  split_ifs <;> linarith [hmem.1, hmem.2]

private lemma measurable_truncPathProb {m r : ℕ} (π : OnlineMultiSelectRule m r) (t : Fin m)
    (b : Fin t.1 → Bool) :
    Measurable (fun h : Fin (t.1 + 1) → ℝ ↦
      truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b) := by
  refine Finset.measurable_prod _ fun s _ ↦ ?_
  have hs_meas : Measurable (fun h : Fin (t.1 + 1) → ℝ ↦
      π.selectProb ⟨s.1, by omega⟩ (fun u : Fin (s.1 + 1) ↦ hInit h ⟨u.1, by omega⟩)
        (fun u : Fin s.1 ↦ b ⟨u.1, by omega⟩)) :=
    (π.measurable_selectProb ⟨s.1, by omega⟩ _).comp
      (Measurable.of_eval fun u ↦ measurable_pi_apply (⟨u.1, by omega⟩ : Fin (t.1 + 1)))
  by_cases hbs : b s = true
  · simp only [hbs, ↓reduceIte]; exact hs_meas
  · simp only [hbs]; exact measurable_const.sub hs_meas

private lemma truncPathProb_snoc {m r : ℕ} (π : OnlineMultiSelectRule m r) {k : ℕ}
    (hk1 : k + 1 ≤ m) (h : Fin (k + 1) → ℝ) (b : Fin k → Bool) (bit : Bool) :
    truncPathProb π (k + 1) hk1 h (Fin.snoc (α := fun _ ↦ Bool) b bit) =
      truncPathProb π k (Nat.le_of_lt hk1) (Fin.init h) b *
        (if bit then π.selectProb ⟨k, hk1⟩ h b else 1 - π.selectProb ⟨k, hk1⟩ h b) := by
  rw [truncPathProb, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hsnoc : (Fin.snoc (α := fun _ ↦ Bool) b bit) s.castSucc = b s :=
      Fin.snoc_castSucc (α := fun _ ↦ Bool) bit b s
    have hpre_h : (fun u : Fin (s.1 + 1) ↦ h ⟨u.1, by omega⟩) =
        fun u : Fin (s.1 + 1) ↦ Fin.init h ⟨u.1, by omega⟩ := by
      ext u; rfl
    have hpre_b :
        (fun u : Fin s.1 ↦ (Fin.snoc (α := fun _ ↦ Bool) b bit) ⟨u.1, by omega⟩) =
          fun u : Fin s.1 ↦ b ⟨u.1, by omega⟩ := by
      ext u
      have hu : (⟨u.1, by omega⟩ : Fin (k + 1)) = (⟨u.1, by omega⟩ : Fin k).castSucc := rfl
      rw [hu, Fin.snoc_castSucc (α := fun _ ↦ Bool)]
    simp only [Fin.val_castSucc, hsnoc, hpre_h, hpre_b]
  · have hlast : (Fin.snoc (α := fun _ ↦ Bool) b bit) (Fin.last k) = bit :=
      Fin.snoc_last (α := fun _ ↦ Bool) bit b
    have hpre_h : (fun u : Fin (k + 1) ↦ h ⟨u.1, by omega⟩) = h := by
      ext u; rfl
    have hpre_b :
        (fun u : Fin k ↦ (Fin.snoc (α := fun _ ↦ Bool) b bit) ⟨u.1, by omega⟩) = b := by
      ext u
      have hu : (⟨u.1, by omega⟩ : Fin (k + 1)) = (⟨u.1, u.2⟩ : Fin k).castSucc := rfl
      rw [hu, Fin.snoc_castSucc (α := fun _ ↦ Bool)]
    simp only [Fin.val_last]
    rw [hlast, hpre_h, hpre_b]

private lemma countTrue_snoc {k : ℕ} (b : Fin k → Bool) (bit : Bool) :
    countTrue (Fin.snoc (α := fun _ ↦ Bool) b bit) = countTrue b + (if bit then 1 else 0) := by
  let S : Finset (Fin (k + 1)) :=
    (Finset.univ.filter (fun s : Fin k ↦ b s = true)).map Fin.castSuccEmb
  have hS_card : S.card = countTrue b := Finset.card_map _
  have hnot : Fin.last k ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _ hx
    have := congrArg Fin.val hx
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  by_cases hbit : bit = true
  · subst hbit
    have hfilt :
        Finset.univ.filter (fun s : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) b true s = true) =
          insert (Fin.last k) S := by
      ext s; refine Fin.lastCases ?_ (fun i ↦ ?_) s
      · simp [Fin.snoc_last (α := fun _ ↦ Bool), S]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.snoc_castSucc (α := fun _ ↦ Bool), Finset.mem_insert, Fin.castSucc_inj,
          Finset.mem_map, Fin.castSuccEmb_apply, S]
        exact ⟨fun hi ↦ Or.inr ⟨i, hi, rfl⟩,
          fun h ↦ by
            rcases h with h0 | ⟨j, hj, hij⟩
            · exact absurd h0 (Fin.castSucc_lt_last i).ne
            · exact hij ▸ hj⟩
    rw [countTrue, hfilt, Finset.card_insert_of_notMem hnot, hS_card]; simp
  · have hbit_f : bit = false := Bool.eq_false_iff.mpr hbit
    subst hbit_f
    have hfilt :
        Finset.univ.filter (fun s : Fin (k + 1) ↦
            Fin.snoc (α := fun _ ↦ Bool) b false s = true) = S := by
      ext s; refine Fin.lastCases ?_ (fun i ↦ ?_) s
      · simp [Fin.snoc_last (α := fun _ ↦ Bool), S]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.snoc_castSucc (α := fun _ ↦ Bool), Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, S]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hij⟩ ↦ hij ▸ hj⟩
    rw [countTrue, hfilt, hS_card]; simp

private lemma truncPathProb_cast {m r : ℕ} (π : OnlineMultiSelectRule m r) {k₁ k₂ : ℕ}
    (hkk : k₁ = k₂) (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m) (h₁ : Fin k₁ → ℝ) (h₂ : Fin k₂ → ℝ)
    (b₁ : Fin k₁ → Bool) (b₂ : Fin k₂ → Bool)
    (hh : ∀ i (hi : i < k₁), h₁ ⟨i, hi⟩ = h₂ ⟨i, hkk ▸ hi⟩)
    (hb : ∀ i (hi : i < k₁), b₁ ⟨i, hi⟩ = b₂ ⟨i, hkk ▸ hi⟩) :
    truncPathProb π k₁ hk₁ h₁ b₁ = truncPathProb π k₂ hk₂ h₂ b₂ := by
  subst hkk
  have hh' : h₁ = h₂ := funext fun i ↦ hh i.1 i.2
  have hb' : b₁ = b₂ := funext fun i ↦ hb i.1 i.2
  subst hh' hb'; rfl

private lemma countTrue_cast {k₁ k₂ : ℕ} (hkk : k₁ = k₂) (b₁ : Fin k₁ → Bool)
    (b₂ : Fin k₂ → Bool) (hb : ∀ i (hi : i < k₁), b₁ ⟨i, hi⟩ = b₂ ⟨i, hkk ▸ hi⟩) :
    countTrue b₁ = countTrue b₂ := by
  subst hkk
  have hb' : b₁ = b₂ := funext fun i ↦ hb i.1 i.2
  subst hb'; rfl

private lemma truncPathProb_eq_zero_of_lt_countTrue {m r : ℕ} (π : OnlineMultiSelectRule m r) :
    ∀ k : ℕ, ∀ (hk : k ≤ m) (h : Fin k → ℝ) (b : Fin k → Bool),
      r < countTrue b → truncPathProb π k hk h b = 0 := by
  intro k; induction k with
  | zero =>
      intro _ _ b hlt
      have : countTrue b = 0 := by simp [countTrue]
      omega
  | succ k ih =>
      intro hk1 h b hlt
      rw [← Fin.snoc_init_self b, truncPathProb_snoc]
      rw [← Fin.snoc_init_self b, countTrue_snoc] at hlt
      by_cases hlast : b (Fin.last k) = true
      · simp only [hlast, ↓reduceIte] at hlt ⊢
        have hr_le : r ≤ countTrue (Fin.init b) := by omega
        have hp0 := π.selectProb_eq_zero_of_card_ge ⟨k, hk1⟩ h (Fin.init b) hr_le
        rw [hp0, mul_zero]
      · have hfalse : b (Fin.last k) = false := Bool.eq_false_iff.mpr hlast
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, add_zero] at hlt
        rw [ih (Nat.le_of_lt hk1) (Fin.init h) (Fin.init b) hlt, zero_mul]

private lemma sum_bool_snoc {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    ∑ b' : Fin (k + 1) → Bool, f b' =
      ∑ b : Fin k → Bool,
        (f (Fin.snoc (α := fun _ ↦ Bool) b true) +
          f (Fin.snoc (α := fun _ ↦ Bool) b false)) := by
  let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2, fun b' ↦ (Fin.init b', b' (Fin.last k)),
      fun ⟨b, bit⟩ ↦ Prod.ext
        (by ext i; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) bit b i)
        (Fin.snoc_last (α := fun _ ↦ Bool) bit b),
      fun b' ↦ Fin.snoc_init_self b'⟩
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_bool]
  rfl

private def stepSelectSum {m r : ℕ} (π : OnlineMultiSelectRule m r) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : ℝ :=
  ∑ b : Fin t.1 → Bool, truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b * π.selectProb t h b

private def remCapSum {m r : ℕ} (π : OnlineMultiSelectRule m r) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) : ℝ :=
  ∑ b : Fin t.1 → Bool,
    truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b * ((r : ℝ) - (countTrue b : ℝ))

private lemma stepSelectSum_nonneg_and_le {m r : ℕ} (π : OnlineMultiSelectRule m r) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) :
    0 ≤ stepSelectSum π t h ∧ stepSelectSum π t h ≤ remCapSum π t h := by
  have h1 : ∀ b : Fin t.1 → Bool,
      0 ≤ truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b * π.selectProb t h b := fun b ↦
    mul_nonneg (truncPathProb_nonneg π _ _ b) (π.selectProb_mem_Icc t h b).1
  have h2 : ∀ b : Fin t.1 → Bool,
      truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b * π.selectProb t h b ≤
        truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b * ((r : ℝ) - (countTrue b : ℝ)) := by
    intro b
    rcases le_or_gt (countTrue b) r with hle | hlt
    · rcases eq_or_lt_of_le hle with heq | hlt_r
      · have hr_le : r ≤ (Finset.univ.filter (fun s : Fin t.1 ↦ b s = true)).card := by
          rw [← countTrue, heq]
        have hp0 := π.selectProb_eq_zero_of_card_ge t h b hr_le
        rw [hp0, mul_zero, heq, sub_self, mul_zero]
      · refine mul_le_mul_of_nonneg_left ?_ (truncPathProb_nonneg π _ _ b)
        have hdiff : (1 : ℝ) ≤ (r : ℝ) - (countTrue b : ℝ) := by
          have : countTrue b + 1 ≤ r := hlt_r
          have : ((countTrue b + 1 : ℕ) : ℝ) ≤ (r : ℝ) := mod_cast this
          push_cast at this; linarith
        exact (π.selectProb_mem_Icc t h b).2.trans hdiff
    · rw [truncPathProb_eq_zero_of_lt_countTrue π t.1 _ _ b hlt, zero_mul, zero_mul]
  exact ⟨Finset.sum_nonneg fun b _ ↦ h1 b, Finset.sum_le_sum fun b _ ↦ h2 b⟩

/-- Behavioral single-choice stopping rule simulating uniform random `J ∈ {1, ..., r}` selection
on an `OnlineMultiSelectRule m r`: at arrival `t`, stops with conditional probability
`stepSelectSum π t h / remCapSum π t h` (or `0` if `remCapSum π t h = 0`). -/
noncomputable def selectToStopRule {m r : ℕ} (π : OnlineMultiSelectRule m r) :
    OnlineStoppingRule m where
  stopProb t h := if remCapSum π t h = 0 then 0 else stepSelectSum π t h / remCapSum π t h
  measurable_stopProb t := by
    have hstep : Measurable (stepSelectSum π t) :=
      Finset.measurable_sum _ fun b _ ↦
        (measurable_truncPathProb π t b).mul (π.measurable_selectProb t b)
    have hrem : Measurable (remCapSum π t) :=
      Finset.measurable_sum _ fun b _ ↦ (measurable_truncPathProb π t b).mul measurable_const
    exact Measurable.ite (measurableSet_eq_fun hrem measurable_const) measurable_const
      (hstep.div hrem)
  stopProb_mem_Icc t h := by
    split_ifs with h0
    · norm_num
    · obtain ⟨hstep_nn, hstep_le⟩ := stepSelectSum_nonneg_and_le π t h
      have hrem_pos : 0 < remCapSum π t h := lt_of_le_of_ne (hstep_nn.trans hstep_le) (Ne.symm h0)
      exact ⟨div_nonneg hstep_nn hrem_pos.le, (div_le_one hrem_pos).mpr hstep_le⟩

private lemma remCapSum_zero {m r : ℕ} (π : OnlineMultiSelectRule m r) {t : Fin m} (ht : t.1 = 0)
    (h : Fin (t.1 + 1) → ℝ) : remCapSum π t h = (r : ℝ) := by
  dsimp only [remCapSum]
  have huniq : ∀ b : Fin t.1 → Bool, truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b *
      ((r : ℝ) - (countTrue b : ℝ)) = (r : ℝ) := fun b ↦ by
    have hct : countTrue b = 0 := by
      have hempty : Finset.univ.filter (fun s : Fin t.1 ↦ b s = true) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun s _ ↦ by have := s.2; omega
      rw [countTrue, hempty, Finset.card_empty]
    have hprob : truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit h) b = 1 := by
      rw [truncPathProb]
      exact Finset.prod_eq_one fun s _ ↦ by have := s.2; omega
    rw [hprob, hct]; simp
  rw [Finset.sum_congr rfl fun b _ ↦ huniq b, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin t.1 → Bool) = 1 := by simp [ht]
  rw [hcard, one_smul]

private lemma remCapSum_succ {m r : ℕ} (π : OnlineMultiSelectRule m r) {t t' : Fin m}
    (htt' : t'.1 = t.1 + 1) (z : Fin m → ℝ) :
    remCapSum π t' (valuePrefix t' z) =
      remCapSum π t (valuePrefix t z) - stepSelectSum π t (valuePrefix t z) := by
  dsimp only [remCapSum, stepSelectSum]
  have heq_t : ∑ b' : Fin t'.1 → Bool,
      truncPathProb π t'.1 (Nat.le_of_lt t'.2) (hInit (valuePrefix t' z)) b' *
        ((r : ℝ) - (countTrue b' : ℝ)) =
      ∑ b' : Fin (t.1 + 1) → Bool,
        truncPathProb π (t.1 + 1) (by omega) (valuePrefix t z) b' *
          ((r : ℝ) - (countTrue b' : ℝ)) := by
    refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr htt')) _ _ fun b' ↦ ?_
    congr 1
    · refine truncPathProb_cast π htt' _ _ _ _ _ _
        (fun i hi ↦ by simp [hInit, valuePrefix_apply]) (fun _ _ ↦ rfl)
    · congr 1; congr 1
      exact countTrue_cast htt' b' _ fun _ _ ↦ rfl
  rw [heq_t, sum_bool_snoc]
  have hinit_eq : Fin.init (valuePrefix t z) = hInit (valuePrefix t z) := by ext s; rfl
  have hstep_b : ∀ b : Fin t.1 → Bool,
      truncPathProb π (t.1 + 1) (by omega) (valuePrefix t z)
          (Fin.snoc (α := fun _ ↦ Bool) b true) *
          ((r : ℝ) - (countTrue (Fin.snoc (α := fun _ ↦ Bool) b true) : ℝ)) +
        truncPathProb π (t.1 + 1) (by omega) (valuePrefix t z)
          (Fin.snoc (α := fun _ ↦ Bool) b false) *
          ((r : ℝ) - (countTrue (Fin.snoc (α := fun _ ↦ Bool) b false) : ℝ)) =
      truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit (valuePrefix t z)) b *
        ((r : ℝ) - (countTrue b : ℝ)) -
      truncPathProb π t.1 (Nat.le_of_lt t.2) (hInit (valuePrefix t z)) b *
        π.selectProb t (valuePrefix t z) b := fun b ↦ by
    rw [truncPathProb_snoc, truncPathProb_snoc, hinit_eq, countTrue_snoc, countTrue_snoc]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun b _ ↦ hstep_b b, Finset.sum_sub_distrib]

private lemma reach_selectToStopRule {m r : ℕ} (hr : 1 ≤ r) (π : OnlineMultiSelectRule m r)
    (z : Fin m → ℝ) :
    ∀ k : ℕ, ∀ t : Fin m, t.1 = k →
      (∏ s ∈ Finset.univ.filter (· < t),
          (1 - (selectToStopRule π).stopProb s (valuePrefix s z))) =
        remCapSum π t (valuePrefix t z) / (r : ℝ) := by
  intro k; induction k with
  | zero =>
      intro t ht
      have hfilt : Finset.univ.filter (· < t) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [Fin.lt_def, ht]; exact Nat.not_lt_zero s.1
      have hr0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      rw [hfilt, Finset.prod_empty, remCapSum_zero π ht, div_self hr0]
  | succ k ih =>
      intro t ht; let t₀ : Fin m := ⟨k, by omega⟩
      have hfilt : Finset.univ.filter (· < t) = insert t₀ (Finset.univ.filter (· < t₀)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, t₀]; omega
      have ht₀_not : t₀ ∉ Finset.univ.filter (· < t₀) := by simp
      rw [hfilt, Finset.prod_insert ht₀_not, mul_comm (1 - _), ih t₀ rfl,
        remCapSum_succ π (t := t₀) (t' := t) ht]
      change (remCapSum π t₀ (valuePrefix t₀ z) / (r : ℝ)) *
          (1 - if remCapSum π t₀ (valuePrefix t₀ z) = 0 then 0
            else stepSelectSum π t₀ (valuePrefix t₀ z) / remCapSum π t₀ (valuePrefix t₀ z)) =
        (remCapSum π t₀ (valuePrefix t₀ z) - stepSelectSum π t₀ (valuePrefix t₀ z)) / (r : ℝ)
      by_cases h0 : remCapSum π t₀ (valuePrefix t₀ z) = 0
      · obtain ⟨hs_nn, hs_le⟩ := stepSelectSum_nonneg_and_le π t₀ (valuePrefix t₀ z)
        have hs0 : stepSelectSum π t₀ (valuePrefix t₀ z) = 0 := by linarith
        simp [h0, hs0]
      · simp only [h0, ↓reduceIte]
        have hr0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
        field_simp [h0, hr0]

private lemma marginal_truncPathProb_select {m r : ℕ} (π : OnlineMultiSelectRule m r)
    (t : Fin m) (z : Fin m → ℝ) :
    ∀ d : ℕ, ∀ (hk : t.1 + 1 + d ≤ m),
      ∑ b : Fin (t.1 + 1 + d) → Bool,
          (if b ⟨t.1, by omega⟩ then
            truncPathProb π (t.1 + 1 + d) hk (fun u ↦ z ⟨u.1, by omega⟩) b else 0) =
        stepSelectSum π t (valuePrefix t z) := by
  intro d; induction d with
  | zero =>
      intro hk
      change ∑ b : Fin (t.1 + 1) → Bool,
          (if b ⟨t.1, Nat.lt_succ_self t.1⟩ then
            truncPathProb π (t.1 + 1) hk (fun u ↦ z ⟨u.1, by omega⟩) b else 0) =
        stepSelectSum π t (valuePrefix t z)
      rw [sum_bool_snoc]
      dsimp only [stepSelectSum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : (Fin.snoc (α := fun _ ↦ Bool) b true) ⟨t.1, Nat.lt_succ_self t.1⟩ = true :=
        Fin.snoc_last (α := fun _ ↦ Bool) true b
      have h2 : (Fin.snoc (α := fun _ ↦ Bool) b false) ⟨t.1, Nat.lt_succ_self t.1⟩ = false :=
        Fin.snoc_last (α := fun _ ↦ Bool) false b
      have heq_h : (fun u : Fin (t.1 + 1) ↦ z ⟨u.1, by omega⟩) = valuePrefix t z := by
        ext u; rw [valuePrefix_apply]
      have hinit_eq : Fin.init (valuePrefix t z) = hInit (valuePrefix t z) := by ext s; rfl
      rw [heq_h, truncPathProb_snoc, truncPathProb_snoc, hinit_eq, h1, h2]
      simp
  | succ d ih =>
      intro hk
      have hEq : (t.1 + 1 + d) + 1 = t.1 + 1 + (d + 1) := by omega
      have hcast :
          ∑ b : Fin (t.1 + 1 + (d + 1)) → Bool,
              (if b ⟨t.1, by omega⟩ then
                truncPathProb π (t.1 + 1 + (d + 1)) hk (fun u ↦ z ⟨u.1, by omega⟩) b else 0) =
            ∑ b : Fin ((t.1 + 1 + d) + 1) → Bool,
              (if b ⟨t.1, by omega⟩ then
                truncPathProb π ((t.1 + 1 + d) + 1) (by omega)
                  (fun u ↦ z ⟨u.1, by omega⟩) b else 0) := by
        refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hEq)) _ _
          fun b ↦ ?_).symm
        have hbt : (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hEq) b) ⟨t.1, by omega⟩ =
            b ⟨t.1, by omega⟩ := rfl
        rw [hbt]
        split_ifs
        · exact (truncPathProb_cast π hEq _ _ _ _ _ _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl).symm
        · rfl
      rw [hcast, sum_bool_snoc]
      have hstep : ∀ b : Fin (t.1 + 1 + d) → Bool,
          (if (Fin.snoc (α := fun _ ↦ Bool) b true) ⟨t.1, by omega⟩ then
              truncPathProb π ((t.1 + 1 + d) + 1) (by omega) (fun u ↦ z ⟨u.1, by omega⟩)
                (Fin.snoc (α := fun _ ↦ Bool) b true)
            else 0) +
          (if (Fin.snoc (α := fun _ ↦ Bool) b false) ⟨t.1, by omega⟩ then
              truncPathProb π ((t.1 + 1 + d) + 1) (by omega) (fun u ↦ z ⟨u.1, by omega⟩)
                (Fin.snoc (α := fun _ ↦ Bool) b false)
            else 0) =
          if b ⟨t.1, by omega⟩ then
            truncPathProb π (t.1 + 1 + d) (by omega) (fun u ↦ z ⟨u.1, by omega⟩) b else 0 :=
        fun b ↦ by
          have hlt : (⟨t.1, by omega⟩ : Fin ((t.1 + 1 + d) + 1)) =
              (⟨t.1, by omega⟩ : Fin (t.1 + 1 + d)).castSucc := rfl
          rw [hlt, Fin.snoc_castSucc (α := fun _ ↦ Bool), Fin.snoc_castSucc (α := fun _ ↦ Bool),
            truncPathProb_snoc, truncPathProb_snoc]
          have hinit_z : Fin.init (fun u : Fin ((t.1 + 1 + d) + 1) ↦ z ⟨u.1, by omega⟩) =
              fun u : Fin (t.1 + 1 + d) ↦ z ⟨u.1, by omega⟩ := by ext u; rfl
          rw [hinit_z]
          by_cases hb : b ⟨t.1, by omega⟩
          · simp [hb]; ring
          · simp [hb]
      rw [Finset.sum_congr rfl fun b _ ↦ hstep b]
      exact ih (by omega)

/-- Exact pointwise reward identity `onlineStoppedRewardOn (selectToStopRule π) z =
(1 / r) * multiSelectRewardOn π z` for every `r ≥ 1` and realized value vector `z`. -/
theorem onlineStoppedRewardOn_selectToStopRule {m r : ℕ} (hr : 1 ≤ r)
    (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ) :
    onlineStoppedRewardOn (selectToStopRule π) z = (1 / (r : ℝ)) * multiSelectRewardOn π z := by
  have hstop : ∀ t : Fin m,
      onlineStopProbAt (selectToStopRule π) z t =
        stepSelectSum π t (valuePrefix t z) / (r : ℝ) := fun t ↦ by
    rw [onlineStopProbAt_apply, reach_selectToStopRule hr π z t.1 t rfl]
    change (remCapSum π t (valuePrefix t z) / (r : ℝ)) *
        (if remCapSum π t (valuePrefix t z) = 0 then 0
          else stepSelectSum π t (valuePrefix t z) / remCapSum π t (valuePrefix t z)) =
      stepSelectSum π t (valuePrefix t z) / (r : ℝ)
    by_cases h0 : remCapSum π t (valuePrefix t z) = 0
    · obtain ⟨hs_nn, hs_le⟩ := stepSelectSum_nonneg_and_le π t (valuePrefix t z)
      have hs0 : stepSelectSum π t (valuePrefix t z) = 0 := by linarith
      simp [h0, hs0]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  have hm_eq : ∀ t : Fin m,
      (∑ b : Fin m → Bool, if b t then multiSelectPathProb π z b else 0) =
        stepSelectSum π t (valuePrefix t z) := fun t ↦ by
    have hmarg := marginal_truncPathProb_select π t z (m - (t.1 + 1)) (by omega)
    have hidx_eq : t.1 + 1 + (m - (t.1 + 1)) = m := by omega
    refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hidx_eq)) _ _
      fun b ↦ ?_).symm.trans hmarg
    have hbt : (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hidx_eq) b) t =
        b ⟨t.1, by omega⟩ := rfl
    rw [hbt]
    split_ifs
    · have hcast := truncPathProb_cast π hidx_eq (by omega) le_rfl
        (fun u ↦ z ⟨u.1, by omega⟩) z b
        (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hidx_eq) b)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hcast, truncPathProb, multiSelectPathProb_apply]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hpre_h : (fun u : Fin (s.1 + 1) ↦ z ⟨u.1, by omega⟩) = valuePrefix s z := by
        ext u; rw [valuePrefix_apply]
      have hpre_b :
          (fun u : Fin s.1 ↦ (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hidx_eq) b)
            ⟨u.1, by omega⟩) =
            selectionPrefix s (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hidx_eq) b) := by
        ext u; rw [selectionPrefix_apply]
      rw [hpre_h, hpre_b]
    · rfl
  rw [onlineStoppedRewardOn_apply, multiSelectRewardOn_apply]
  have h1 : ∑ t : Fin m, z t * onlineStopProbAt (selectToStopRule π) z t =
      (1 / (r : ℝ)) * ∑ t : Fin m, z t * stepSelectSum π t (valuePrefix t z) := by
    simp_rw [hstop, div_eq_mul_inv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h2 : ∑ b : Fin m → Bool, multiSelectPathProb π z b * (∑ t : Fin m, if b t then z t else 0) =
      ∑ t : Fin m, z t * stepSelectSum π t (valuePrefix t z) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hif : ∑ b : Fin m → Bool, multiSelectPathProb π z b * (if b t then z t else 0) =
        z t * ∑ b : Fin m → Bool, if b t then multiSelectPathProb π z b else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    rw [hif, hm_eq t]
  rw [h1, h2]

/-- Multi-selection moment-based prophet impossibility:
with `b_r = prophetUpperConst r` and `m_0(r) = prophetMinHorizon r`, for every `m ≥ m_0(r)` and
every moment-based `r`-selection policy `pol`, there exists an admissible length-`m` product
instance `ψ` on which
`momentMultiSelectReward pol ψ ≤ (r * b_r / Real.log m) * orderStatBenchmark r ψ`. -/
theorem prophet_r_selection {r m : ℕ} (hr : 1 ≤ r) (hm : prophetMinHorizon r ≤ m)
    (pol : MomentBasedMultiSelectPolicy m r) :
    ∃ ψ : Fin m → Measure ℝ,
      IsAdmissibleProductInstance m ψ ∧
      momentMultiSelectReward pol ψ ≤
        ((r : ℝ) * prophetUpperConst r / Real.log (m : ℝ)) * orderStatBenchmark r ψ := by
  let polStop : MomentBasedStoppingPolicy m := fun M ↦ selectToStopRule (pol M)
  have hm_4N : 4 * (prophetBlockBase r) ^ 2 ≤ m := (four_mul_sq_le_prophetMinHorizon r).trans hm
  obtain ⟨ψ, hψ, _, hbound⟩ := prophet_upper_witness hr hm_4N polStop
  refine ⟨ψ, hψ, ?_⟩
  have hrew : momentStoppedReward polStop ψ = (1 / (r : ℝ)) * momentMultiSelectReward pol ψ := by
    rw [momentStoppedReward_apply, momentMultiSelectReward_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      onlineStoppedRewardOn_selectToStopRule hr (pol (fun i ↦ momentSeq (ψ i))) z)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
  calc momentMultiSelectReward pol ψ
      = (r : ℝ) * momentStoppedReward polStop ψ := by rw [hrew]; field_simp
    _ ≤ (r : ℝ) * ((prophetUpperConst r / Real.log (m : ℝ)) * orderStatBenchmark r ψ) :=
        mul_le_mul_of_nonneg_left hbound hr_pos.le
    _ = ((r : ℝ) * prophetUpperConst r / Real.log (m : ℝ)) * orderStatBenchmark r ψ := by ring

end Papers.arxiv_2609_31090
