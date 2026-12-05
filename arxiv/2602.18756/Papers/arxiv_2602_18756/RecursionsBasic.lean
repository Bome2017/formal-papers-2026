module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# DP Monotonicity, Causal Online Policies, and Tail-Integral Recursions

Exact dynamic-programming monotonicity, Bellman optimality over causal Borel-measurable online
policies, and tail-integral recursions for the optimal DP value function and acceptance thresholds
(`arXiv:2602.18756`).

## Main declarations

- `Papers.arxiv_2602_18756.dpValue_mono_right`, `Papers.arxiv_2602_18756.dpValue_mono_left`,
  `Papers.arxiv_2602_18756.dpThreshold_nonneg`, `Papers.arxiv_2602_18756.dpValue_le_mul_mean`,
  `Papers.arxiv_2602_18756.dpValue_le_mul_mean_of_le`,
  `Papers.arxiv_2602_18756.dpValue_eq_iSup_threshold`,
  `Papers.arxiv_2602_18756.dpStepObj_dpThreshold_eq`: monotonicity, mean bound, and Bellman
  optimality (`eq:dp`).
- `Papers.arxiv_2602_18756.OnlinePolicy`, `Papers.arxiv_2602_18756.onlinePolicyReward`,
  `Papers.arxiv_2602_18756.onlinePolicyValue`,
  `Papers.arxiv_2602_18756.onlinePolicyValue_le_dpValue`,
  `Papers.arxiv_2602_18756.exists_onlinePolicy_eq_dpValue`: causal Borel-measurable online
  policies and optimality of `dpValue`.
- `Papers.arxiv_2602_18756.expectation_pos_sub_eq_integral_survivalFun`,
  `Papers.arxiv_2602_18756.setIntegral_survivalFun_Ioi_eq_Ioo`,
  `Papers.arxiv_2602_18756.dpValue_rec_tailIntegral`,
  `Papers.arxiv_2602_18756.dpThreshold_succ_rec`: tail-integral recursion (`lem:dp-recursive`)
  and threshold recursion (`eq:tau-recursion`).

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2602.18756`):
- Section 3: DP Bellman formulation and causal online policy optimality.
- Section 6: tail-integral DP recursion.
- Appendix: DP threshold recursion.

## Formalization Notes

None in the DP monotonicity, online-policy optimality, or DP tail-integral recursion results.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. DP Monotonicity, Mean Bounds, and Bellman Optimality -/

private theorem ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    0 ≤ᵐ[μ] (fun x : ℝ ↦ x) := by
  rw [EventuallyLE, ae_iff]
  convert hμ0 using 2
  ext x
  simp

private theorem integral_id_nonneg {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    0 ≤ ∫ x : ℝ, x ∂μ :=
  integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hμ0)

private theorem integrable_pos_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - τ) 0) μ :=
  (hint.sub (integrable_const τ)).sup (integrable_const 0)

theorem dpValue_eq_integral_max (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) :
    dpValue μ (t + 1) (j + 1) =
      ∫ x, max (dpValue μ t (j + 1)) (x + dpValue μ t j) ∂μ := by
  rw [dpValue_succ_succ]
  have hint_pos := integrable_pos_sub hint (dpValue μ t (j + 1) - dpValue μ t j)
  have hconst : ∫ _ : ℝ, dpValue μ t (j + 1) ∂μ = dpValue μ t (j + 1) := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  nth_rw 1 [← hconst]
  rw [← integral_add (integrable_const _) hint_pos]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases le_total (x + dpValue μ t j) (dpValue μ t (j + 1)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

theorem dpValue_mono_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) :
    dpValue μ t j ≤ dpValue μ t (j + 1) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero =>
          simp only [dpValue_zero_right]
          exact dpValue_nonneg μ (t + 1) 1
      | succ j =>
          rw [dpValue_eq_integral_max μ hint t j,
            dpValue_eq_integral_max μ hint t (j + 1)]
          have hi1 : Integrable (fun x ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) μ :=
            (integrable_const _).sup (hint.add (integrable_const _))
          have hi2 : Integrable
              (fun x ↦ max (dpValue μ t (j + 2)) (x + dpValue μ t (j + 1))) μ :=
            (integrable_const _).sup (hint.add (integrable_const _))
          refine integral_mono hi1 hi2 fun x ↦ ?_
          exact max_le_max (ih (j + 1)) (add_le_add_right (ih j) x)

theorem dpThreshold_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) :
    0 ≤ dpThreshold μ t j := by
  cases j with
  | zero => simp
  | succ j =>
      rw [dpThreshold_def, Nat.add_sub_cancel]
      exact sub_nonneg.mpr (dpValue_mono_right μ hint (t - 1) j)

theorem dpValue_mono_left (μ : Measure ℝ) (t j : ℕ) :
    dpValue μ t j ≤ dpValue μ (t + 1) j := by
  cases j with
  | zero => simp
  | succ j =>
      rw [dpValue_succ_succ]
      exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ le_max_right _ _)

theorem dpValue_le_mul_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (t j : ℕ) :
    dpValue μ t j ≤ (t : ℝ) * ∫ x, x ∂μ := by
  have hmean : 0 ≤ ∫ x, x ∂μ := integral_id_nonneg hμ0
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero =>
          simp only [dpValue_zero_right]
          positivity
      | succ j =>
          rw [dpValue_eq_integral_max μ hint t j]
          have hi : Integrable (fun x ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) μ :=
            (integrable_const _).sup (hint.add (integrable_const _))
          have hbound : (fun x : ℝ ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) ≤ᵐ[μ]
              (fun x : ℝ ↦ x + (t : ℝ) * ∫ y, y ∂μ) := by
            filter_upwards [ae_nonneg_of_measure_Iio_zero hμ0] with x hx
            exact max_le (le_add_of_nonneg_of_le hx (ih (j + 1))) (add_le_add_right (ih j) x)
          have hint_id : Integrable (fun x : ℝ ↦ x) μ := hint
          calc
            ∫ x, max (dpValue μ t (j + 1)) (x + dpValue μ t j) ∂μ
              ≤ ∫ x, (x + (t : ℝ) * ∫ y, y ∂μ) ∂μ :=
                integral_mono_ae hi (hint_id.add (integrable_const _)) hbound
            _ = (∫ x, x ∂μ) + (t : ℝ) * ∫ y, y ∂μ := by
                rw [integral_add hint_id (integrable_const _), integral_const, smul_eq_mul,
                  probReal_univ, one_mul]
            _ = ((t + 1 : ℕ) : ℝ) * ∫ x, x ∂μ := by push_cast; ring

theorem dpValue_le_mul_mean_of_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {t j : ℕ} (htj : t ≤ j) :
    dpValue μ t j ≤ (j : ℝ) * ∫ x, x ∂μ :=
  (dpValue_le_mul_mean μ hμ0 hint t j).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htj) (integral_id_nonneg hμ0))

theorem dpStepObj_dpThreshold_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) :
    dpStepObj μ (dpValue μ t (j + 1)) (dpValue μ t j) (dpThreshold μ (t + 1) (j + 1)) =
      dpValue μ (t + 1) (j + 1) := by
  rw [dpStepObj_eq_add_setIntegral μ hint, dpThreshold_succ_succ, dpValue_succ_succ]
  congr 1
  let τ := dpValue μ t (j + 1) - dpValue μ t j
  calc
    ∫ x in Set.Ici τ, (x - τ) ∂μ
      = ∫ x in Set.Ici τ, max (x - τ) 0 ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
        exact (max_eq_left (sub_nonneg.mpr hx)).symm
    _ = ∫ x, max (x - τ) 0 ∂μ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        rw [Set.mem_Ici, not_le] at hx
        exact max_eq_right (sub_nonpos.mpr hx.le)

theorem dpValue_eq_iSup_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) :
    dpValue μ (t + 1) (j + 1) =
      ⨆ τ ∈ Set.Ici (0 : ℝ), dpStepObj μ (dpValue μ t (j + 1)) (dpValue μ t j) τ := by
  let M := dpValue μ (t + 1) (j + 1)
  let g := dpStepObj μ (dpValue μ t (j + 1)) (dpValue μ t j)
  have hM0 : 0 ≤ M := dpValue_nonneg μ (t + 1) (j + 1)
  have hle : ∀ τ : ℝ, (⨆ (_ : τ ∈ Set.Ici (0 : ℝ)), g τ) ≤ M := fun τ ↦ by
    dsimp only [g, M]
    rw [dpValue_succ_succ]
    exact Real.iSup_le (fun _ ↦ dpStepObj_le_dpValue_step μ hint _ _ τ) (by
      rw [← dpValue_succ_succ]; exact hM0)
  have hBdd : BddAbove (Set.range fun τ : ℝ ↦ ⨆ (_ : τ ∈ Set.Ici (0 : ℝ)), g τ) :=
    ⟨M, Set.forall_mem_range.mpr hle⟩
  refine le_antisymm ?_ (Real.iSup_le hle hM0)
  let τ₀ := dpThreshold μ (t + 1) (j + 1)
  have hτ₀ : τ₀ ∈ Set.Ici (0 : ℝ) := dpThreshold_nonneg μ hint (t + 1) (j + 1)
  have hBdd₀ : BddAbove (Set.range fun _ : τ₀ ∈ Set.Ici (0 : ℝ) ↦ g τ₀) :=
    ⟨g τ₀, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩
  calc
    M = g τ₀ := (dpStepObj_dpThreshold_eq μ hint t j).symm
    _ ≤ ⨆ (_ : τ₀ ∈ Set.Ici (0 : ℝ)), g τ₀ := le_ciSup hBdd₀ hτ₀
    _ ≤ ⨆ τ : ℝ, ⨆ (_ : τ ∈ Set.Ici (0 : ℝ)), g τ := le_ciSup hBdd τ₀

/-! ### 2. Causal Online Policies and Bellman Optimality -/

/-- A causal, Borel-measurable sequential selection policy over `n` arrivals.
At step `i : Fin n`, given remaining budget `rem : ℕ`, past prefix `Fin i → ℝ`, and current
arrival `ℝ`, `decide i rem prefix x` returns `true` iff item `i` is accepted (when `0 < rem`). -/
structure OnlinePolicy (n : ℕ) where
  /-- Acceptance decision at arrival `i` given budget, prefix history, and current value. -/
  decide : (i : Fin n) → ℕ → (Fin i → ℝ) → ℝ → Bool
  /-- Measurability of the acceptance decision in the prefix history and current arrival. -/
  measurable_decide : ∀ (i : Fin n) (rem : ℕ),
    Measurable fun p : (Fin i → ℝ) × ℝ ↦ decide i rem p.1 p.2

@[ext]
theorem OnlinePolicy.ext {n : ℕ} {π₁ π₂ : OnlinePolicy n}
    (h : π₁.decide = π₂.decide) : π₁ = π₂ := by
  cases π₁; cases π₂; congr

/-- Induced causal policy on the remaining `n` arrivals after observing first arrival `x₀`. -/
def OnlinePolicy.tail {n : ℕ} (π : OnlinePolicy (n + 1)) (x₀ : ℝ) : OnlinePolicy n where
  decide i rem p y := π.decide i.succ rem (Fin.cons x₀ p) y
  measurable_decide i rem := by
    have hm1 : Measurable
        (fun p : (Fin i → ℝ) × ℝ ↦ (Fin.cons x₀ p.1 : Fin (i.1 + 1) → ℝ)) :=
      measurable_pi_iff.mpr fun j ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [Fin.cons_zero]
          exact measurable_const
        · simp only [Fin.cons_succ]
          exact (measurable_pi_apply k).comp measurable_fst
    exact (π.measurable_decide i.succ rem).comp (hm1.prodMk measurable_snd)

@[simp]
theorem OnlinePolicy.tail_decide {n : ℕ} (π : OnlinePolicy (n + 1)) (x₀ : ℝ)
    (i : Fin n) (rem : ℕ) (p : Fin i → ℝ) (y : ℝ) :
    (π.tail x₀).decide i rem p y = π.decide i.succ rem (Fin.cons x₀ p) y := by
  rfl

/-- Single arrival transition `(remainingBudget, cumulativeReward)` of causal policy `π`. -/
noncomputable def onlinePolicyStep {n : ℕ} (π : OnlinePolicy n) (x : Fin n → ℝ)
    (i : Fin n) (st : ℕ × ℝ) : ℕ × ℝ :=
  if 0 < st.1 ∧ π.decide i st.1 (fun j : Fin i ↦ x ⟨j.1, by omega⟩) (x i) = true then
    (st.1 - 1, st.2 + x i)
  else
    st

theorem onlinePolicyStep_def {n : ℕ} (π : OnlinePolicy n) (x : Fin n → ℝ)
    (i : Fin n) (st : ℕ × ℝ) :
    onlinePolicyStep π x i st =
      if 0 < st.1 ∧ π.decide i st.1 (fun j : Fin i ↦ x ⟨j.1, by omega⟩) (x i) = true then
        (st.1 - 1, st.2 + x i)
      else
        st := by
  rfl

/-- Sequential execution state `(remainingBudget, cumulativeReward)` of `π` on `x`. -/
noncomputable def onlinePolicyRun {n : ℕ} (k : ℕ) (π : OnlinePolicy n) (x : Fin n → ℝ) :
    ℕ × ℝ :=
  (List.finRange n).foldl (fun st i ↦ onlinePolicyStep π x i st) (k, 0)

theorem onlinePolicyRun_def {n : ℕ} (k : ℕ) (π : OnlinePolicy n) (x : Fin n → ℝ) :
    onlinePolicyRun k π x =
      (List.finRange n).foldl (fun st i ↦ onlinePolicyStep π x i st) (k, 0) := by
  rfl

/-- Total reward collected by causal policy `π` with budget `k` on arrival sequence `x`. -/
noncomputable def onlinePolicyReward (n k : ℕ) (π : OnlinePolicy n) (x : Fin n → ℝ) : ℝ :=
  (onlinePolicyRun k π x).2

theorem onlinePolicyReward_def (n k : ℕ) (π : OnlinePolicy n) (x : Fin n → ℝ) :
    onlinePolicyReward n k π x = (onlinePolicyRun k π x).2 := by
  rfl

private theorem foldl_onlinePolicyStep_add {n : ℕ} (π : OnlinePolicy n) (x : Fin n → ℝ)
    (l : List (Fin n)) (rem : ℕ) (acc : ℝ) :
    l.foldl (fun st i ↦ onlinePolicyStep π x i st) (rem, acc) =
      ((l.foldl (fun st i ↦ onlinePolicyStep π x i st) (rem, 0)).1,
        acc + (l.foldl (fun st i ↦ onlinePolicyStep π x i st) (rem, 0)).2) := by
  induction l generalizing rem acc with
  | nil => simp
  | cons i l ih =>
      simp only [List.foldl_cons]
      have hstep : onlinePolicyStep π x i (rem, acc) =
          ((onlinePolicyStep π x i (rem, 0)).1, acc + (onlinePolicyStep π x i (rem, 0)).2) := by
        rw [onlinePolicyStep_def, onlinePolicyStep_def]
        dsimp only
        split_ifs <;> simp
      rw [hstep]
      have hstep0 : onlinePolicyStep π x i (rem, 0) =
          ((onlinePolicyStep π x i (rem, 0)).1, (onlinePolicyStep π x i (rem, 0)).2) := rfl
      rw [ih _ (acc + _)]
      nth_rw 2 [hstep0]
      nth_rw 3 [hstep0]
      rw [ih _ (onlinePolicyStep π x i (rem, 0)).2]
      ext <;> simp [add_assoc]

private theorem foldl_onlinePolicyStep_map_succ {n : ℕ} (π : OnlinePolicy (n + 1))
    (x : Fin (n + 1) → ℝ) (l : List (Fin n)) (st : ℕ × ℝ) :
    (l.map Fin.succ).foldl (fun s i ↦ onlinePolicyStep π x i s) st =
      l.foldl (fun s i ↦ onlinePolicyStep (π.tail (x 0)) (Fin.tail x) i s) st := by
  induction l generalizing st with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hstep : onlinePolicyStep π x i.succ st =
          onlinePolicyStep (π.tail (x 0)) (Fin.tail x) i st := by
        rw [onlinePolicyStep_def, onlinePolicyStep_def]
        dsimp only [OnlinePolicy.tail, Fin.tail]
        have hpref : (fun j : Fin (i.succ : ℕ) ↦ x ⟨j.1, by omega⟩) =
            Fin.cons (x 0) (fun j : Fin i ↦ x ⟨j.1 + 1, by omega⟩) := by
          funext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
        rw [hpref]
        rfl
      rw [hstep, ih]

private theorem foldl_onlinePolicyStep_zero_budget {n : ℕ} (π : OnlinePolicy n) (x : Fin n → ℝ)
    (l : List (Fin n)) (acc : ℝ) :
    l.foldl (fun st i ↦ onlinePolicyStep π x i st) (0, acc) = (0, acc) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [List.foldl_cons]
      have hstep : onlinePolicyStep π x i (0, acc) = (0, acc) := by
        simp [onlinePolicyStep]
      rw [hstep, ih]

@[simp]
theorem onlinePolicyReward_zero_left (k : ℕ) (π : OnlinePolicy 0) (x : Fin 0 → ℝ) :
    onlinePolicyReward 0 k π x = 0 := by
  rfl

@[simp]
theorem onlinePolicyReward_zero_right (n : ℕ) (π : OnlinePolicy n) (x : Fin n → ℝ) :
    onlinePolicyReward n 0 π x = 0 := by
  rw [onlinePolicyReward_def, onlinePolicyRun_def, foldl_onlinePolicyStep_zero_budget]

theorem onlinePolicyReward_succ_succ (n k : ℕ) (π : OnlinePolicy (n + 1))
    (x : Fin (n + 1) → ℝ) :
    onlinePolicyReward (n + 1) (k + 1) π x =
      if π.decide 0 (k + 1) (fun _ ↦ 0) (x 0) then
        x 0 + onlinePolicyReward n k (π.tail (x 0)) (Fin.tail x)
      else
        onlinePolicyReward n (k + 1) (π.tail (x 0)) (Fin.tail x) := by
  rw [onlinePolicyReward_def, onlinePolicyRun_def, List.finRange_succ, List.foldl_cons]
  have h0 : (fun j : Fin (0 : Fin (n + 1)) ↦ x ⟨j.1, by omega⟩) = fun _ ↦ 0 := by
    funext j; exact absurd j.isLt (by simp)
  rw [onlinePolicyStep_def]
  dsimp only
  rw [h0]
  by_cases h : π.decide 0 (k + 1) (fun _ ↦ 0) (x 0) = true
  · have hcond : 0 < k + 1 ∧ π.decide 0 (k + 1) (fun _ ↦ 0) (x 0) = true := ⟨Nat.succ_pos k, h⟩
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc),
      ite_eq_left_iff.mpr (fun hc ↦ absurd h hc),
      Nat.add_sub_cancel, zero_add, foldl_onlinePolicyStep_add, foldl_onlinePolicyStep_map_succ]
    rfl
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 h),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
      foldl_onlinePolicyStep_map_succ]
    rfl

private theorem measurable_onlinePolicyStep {n : ℕ} (π : OnlinePolicy n) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (ℕ × ℝ) ↦ onlinePolicyStep π p.1 i p.2) := by
  simp_rw [onlinePolicyStep_def]
  have hp1 : Measurable (fun p : (Fin n → ℝ) × (ℕ × ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hp2 : Measurable (fun p : (Fin n → ℝ) × (ℕ × ℝ) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hpref : Measurable (fun p : (Fin n → ℝ) × (ℕ × ℝ) ↦
      ((fun j : Fin i ↦ p.1 ⟨j.1, by omega⟩), p.1 i)) :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_fst)
  have hset : MeasurableSet
      {p : (Fin n → ℝ) × (ℕ × ℝ) |
        0 < p.2.1 ∧ π.decide i p.2.1 (fun j : Fin i ↦ p.1 ⟨j.1, by omega⟩) (p.1 i) = true} := by
    have heq : {p : (Fin n → ℝ) × (ℕ × ℝ) |
        0 < p.2.1 ∧ π.decide i p.2.1 (fun j : Fin i ↦ p.1 ⟨j.1, by omega⟩) (p.1 i) = true} =
        {p | 0 < p.2.1} ∩ ⋃ r : ℕ, ({p | p.2.1 = r} ∩
          {p | π.decide i r (fun j : Fin i ↦ p.1 ⟨j.1, by omega⟩) (p.1 i) = true}) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, p.2.1, rfl, h2⟩, fun ⟨h1, r, hr, h2⟩ ↦ ⟨h1, hr ▸ h2⟩⟩
    rw [heq]
    refine MeasurableSet.inter (measurableSet_lt measurable_const hp1)
      (MeasurableSet.iUnion fun r ↦ MeasurableSet.inter (hp1 (measurableSet_singleton r)) ?_)
    exact ((π.measurable_decide i r).comp hpref) (measurableSet_singleton true)
  refine Measurable.ite hset ?_ measurable_snd
  exact Measurable.prodMk ((measurable_from_top (f := fun m : ℕ ↦ m - 1)).comp hp1)
    (hp2.add ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_onlinePolicyReward (n k : ℕ) (π : OnlinePolicy n) :
    Measurable (onlinePolicyReward n k π) := by
  have hfold : ∀ (l : List (Fin n)) (f : (Fin n → ℝ) → ℕ × ℝ), Measurable f →
      Measurable (fun x : Fin n → ℝ ↦ l.foldl (fun st i ↦ onlinePolicyStep π x i st) (f x)) := by
    intro l
    induction l with
    | nil => intro f hf; exact hf
    | cons i l ih =>
        intro f hf
        simp only [List.foldl_cons]
        exact ih _ ((measurable_onlinePolicyStep π i).comp (measurable_id.prodMk hf))
  exact (measurable_snd (α := ℕ) (β := ℝ)).comp
    (hfold (List.finRange n) (fun _ ↦ (k, 0)) measurable_const)

theorem exists_finset_card_le_onlinePolicyReward_eq (n k : ℕ) (π : OnlinePolicy n)
    (x : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ onlinePolicyReward n k π x = ∑ i ∈ S, x i := by
  induction n generalizing k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
      cases k with
      | zero => exact ⟨∅, by simp, by simp⟩
      | succ k =>
          rw [onlinePolicyReward_succ_succ]
          split_ifs with h
          · obtain ⟨S, hcard, hsum⟩ := ih k (π.tail (x 0)) (Fin.tail x)
            refine ⟨insert 0 (S.map (Fin.succEmb n)), ?_, ?_⟩
            · have h0 : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Fin.succEmb]
              rw [Finset.card_insert_of_notMem h0, Finset.card_map]
              omega
            · have h0 : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Fin.succEmb]
              rw [Finset.sum_insert h0, Finset.sum_map, hsum]
              rfl
          · obtain ⟨S, hcard, hsum⟩ := ih (k + 1) (π.tail (x 0)) (Fin.tail x)
            refine ⟨S.map (Fin.succEmb n), ?_, ?_⟩
            · rw [Finset.card_map]; exact hcard
            · rw [Finset.sum_map, hsum]; rfl

theorem integrable_onlinePolicyReward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) (π : OnlinePolicy n) :
    Integrable (onlinePolicyReward n k π) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hdom : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i|)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hint.abs
  refine hdom.mono' (measurable_onlinePolicyReward n k π).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨S, _, hsum⟩ := exists_finset_card_le_onlinePolicyReward_eq n k π x
  rw [hsum, Real.norm_eq_abs]
  calc
    |∑ i ∈ S, x i| ≤ ∑ i ∈ S, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _

/-- Expected reward of causal online policy `π` over `n` i.i.d. draws from `μ` with budget `k`. -/
noncomputable def onlinePolicyValue (μ : Measure ℝ) (n k : ℕ) (π : OnlinePolicy n) : ℝ :=
  ∫ x, onlinePolicyReward n k π x ∂(Measure.pi fun _ : Fin n ↦ μ)

theorem onlinePolicyValue_def (μ : Measure ℝ) (n k : ℕ) (π : OnlinePolicy n) :
    onlinePolicyValue μ n k π =
      ∫ x, onlinePolicyReward n k π x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rfl

private theorem onlinePolicyValue_succ_succ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) (π : OnlinePolicy (n + 1)) :
    onlinePolicyValue μ (n + 1) (k + 1) π =
      ∫ x₀, (if π.decide 0 (k + 1) (fun _ ↦ 0) x₀ then
        x₀ + onlinePolicyValue μ n k (π.tail x₀)
      else
        onlinePolicyValue μ n (k + 1) (π.tail x₀)) ∂μ := by
  rw [onlinePolicyValue_def]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm (μ.prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  have hint_prod : Integrable
      (fun z : ℝ × (Fin n → ℝ) ↦ onlinePolicyReward (n + 1) (k + 1) π (Fin.cons z.1 z.2))
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
    have hcomp := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_onlinePolicyReward μ hint (n + 1) (k + 1) π)
    convert hcomp using 1
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← hmp.integral_comp' (onlinePolicyReward (n + 1) (k + 1) π)]
  have heq : (fun z : ℝ × (Fin n → ℝ) ↦ onlinePolicyReward (n + 1) (k + 1) π (e.symm z)) =
      fun z ↦ onlinePolicyReward (n + 1) (k + 1) π (Fin.cons z.1 z.2) := by
    ext z; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [heq, integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  have hfun : (fun x' : Fin n → ℝ ↦
      onlinePolicyReward (n + 1) (k + 1) π (Fin.cons x₀ x')) =
      fun x' ↦ if π.decide 0 (k + 1) (fun _ ↦ 0) x₀ then
        x₀ + onlinePolicyReward n k (π.tail x₀) x'
      else
        onlinePolicyReward n (k + 1) (π.tail x₀) x' := by
    ext x'
    rw [onlinePolicyReward_succ_succ, Fin.cons_zero, Fin.tail_cons]
  rw [hfun]
  split_ifs with h
  · rw [integral_add (integrable_const x₀) (integrable_onlinePolicyReward μ hint n k (π.tail x₀)),
      integral_const, smul_eq_mul, probReal_univ, one_mul, onlinePolicyValue_def]
  · rw [onlinePolicyValue_def]

theorem onlinePolicyValue_le_dpValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) (π : OnlinePolicy n) :
    onlinePolicyValue μ n k π ≤ dpValue μ n k := by
  induction n generalizing k with
  | zero => simp [onlinePolicyValue]
  | succ n ih =>
      cases k with
      | zero => simp [onlinePolicyValue]
      | succ k =>
          rw [onlinePolicyValue_succ_succ μ hint n k π, dpValue_eq_integral_max μ hint n k]
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
          have hmp : MeasurePreserving e.symm (μ.prod (Measure.pi fun _ : Fin n ↦ μ))
              (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
            (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
          have hint_prod : Integrable
              (fun z : ℝ × (Fin n → ℝ) ↦
                onlinePolicyReward (n + 1) (k + 1) π (Fin.cons z.1 z.2))
              (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
            have hcomp := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
              (integrable_onlinePolicyReward μ hint (n + 1) (k + 1) π)
            convert hcomp using 1
            ext z
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hint_left : Integrable (fun x₀ : ℝ ↦
              if π.decide 0 (k + 1) (fun _ ↦ 0) x₀ then
                x₀ + onlinePolicyValue μ n k (π.tail x₀)
              else
                onlinePolicyValue μ n (k + 1) (π.tail x₀)) μ := by
            have hL := hint_prod.integral_prod_left
            convert hL using 1
            ext x₀
            have hfun : (fun x' : Fin n → ℝ ↦
                onlinePolicyReward (n + 1) (k + 1) π (Fin.cons x₀ x')) =
                fun x' ↦ if π.decide 0 (k + 1) (fun _ ↦ 0) x₀ then
                  x₀ + onlinePolicyReward n k (π.tail x₀) x'
                else
                  onlinePolicyReward n (k + 1) (π.tail x₀) x' := by
              ext x'
              rw [onlinePolicyReward_succ_succ, Fin.cons_zero, Fin.tail_cons]
            rw [hfun]
            split_ifs
            · rw [integral_add (integrable_const x₀)
                  (integrable_onlinePolicyReward μ hint n k (π.tail x₀)),
                integral_const, smul_eq_mul, probReal_univ, one_mul, onlinePolicyValue_def]
            · rw [onlinePolicyValue_def]
          have hint_right :
              Integrable (fun x₀ : ℝ ↦ max (dpValue μ n (k + 1)) (x₀ + dpValue μ n k)) μ :=
            (integrable_const _).sup (hint.add (integrable_const _))
          refine integral_mono hint_left hint_right fun x₀ ↦ ?_
          split_ifs
          · exact le_trans (add_le_add_right (ih k (π.tail x₀)) x₀) (le_max_right _ _)
          · exact le_trans (ih (k + 1) (π.tail x₀)) (le_max_left _ _)

/-- Optimal DP threshold policy over `n` arrivals using threshold `dpThreshold μ (n - i) rem`. -/
noncomputable def dpOptimalPolicy (μ : Measure ℝ) (n : ℕ) : OnlinePolicy n where
  decide i rem _ x := decide (dpThreshold μ (n - i) rem ≤ x)
  measurable_decide i rem := by
    classical
    have hm : Measurable (fun x : ℝ ↦ decide (dpThreshold μ (n - i) rem ≤ x)) := by
      intro s _
      have heq : (fun x : ℝ ↦ decide (dpThreshold μ (n - i) rem ≤ x)) ⁻¹' s =
          (if true ∈ s then Set.Ici (dpThreshold μ (n - i) rem) else ∅) ∪
            (if false ∈ s then Set.Iio (dpThreshold μ (n - i) rem) else ∅) := by
        ext x
        by_cases h : dpThreshold μ (n - i) rem ≤ x
        · simp [h, not_lt_of_ge h]
        · simp [h, lt_of_not_ge h]
      rw [heq]
      refine MeasurableSet.union ?_ ?_ <;> split_ifs <;> simp [measurableSet_Ici, measurableSet_Iio]
    exact hm.comp measurable_snd

@[simp]
theorem dpOptimalPolicy_decide (μ : Measure ℝ) (n : ℕ) (i : Fin n) (rem : ℕ)
    (p : Fin i → ℝ) (x : ℝ) :
    (dpOptimalPolicy μ n).decide i rem p x = decide (dpThreshold μ (n - i) rem ≤ x) := by
  rfl

private theorem dpOptimalPolicy_tail (μ : Measure ℝ) (n : ℕ) (x₀ : ℝ) :
    (dpOptimalPolicy μ (n + 1)).tail x₀ = dpOptimalPolicy μ n := by
  ext i rem p y
  dsimp [OnlinePolicy.tail, dpOptimalPolicy]
  rw [decide_eq_decide]
  have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
  rw [hsub]

theorem onlinePolicyValue_dpOptimalPolicy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) :
    onlinePolicyValue μ n k (dpOptimalPolicy μ n) = dpValue μ n k := by
  induction n generalizing k with
  | zero => simp [onlinePolicyValue]
  | succ n ih =>
      cases k with
      | zero => simp [onlinePolicyValue]
      | succ k =>
          rw [onlinePolicyValue_succ_succ μ hint n k (dpOptimalPolicy μ (n + 1)),
            dpValue_eq_integral_max μ hint n k]
          refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
          dsimp only
          rw [dpOptimalPolicy_tail, ih k, ih (k + 1)]
          dsimp only [dpOptimalPolicy]
          simp only [Fin.val_zero, Nat.sub_zero, dpThreshold_succ_succ]
          split_ifs with h
          · have hle : dpValue μ n (k + 1) ≤ x₀ + dpValue μ n k := by
              have := of_decide_eq_true h
              linarith
            exact (max_eq_right hle).symm
          · have hle : x₀ + dpValue μ n k ≤ dpValue μ n (k + 1) := by
              have : ¬ (dpValue μ n (k + 1) - dpValue μ n k ≤ x₀) := fun hc ↦
                h (decide_eq_true hc)
              linarith
            exact (max_eq_left hle).symm

theorem exists_onlinePolicy_eq_dpValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) :
    ∃ π : OnlinePolicy n, onlinePolicyValue μ n k π = dpValue μ n k :=
  ⟨dpOptimalPolicy μ n, onlinePolicyValue_dpOptimalPolicy μ hint n k⟩

/-! ### 3. Tail-Integral Recursions for `dpValue` and `dpThreshold` -/

theorem expectation_pos_sub_eq_integral_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) :
    ∫ x, max (x - τ) 0 ∂μ = ∫ u in Set.Ioi τ, survivalFun μ u := by
  rw [integral_survivalFun_Ioi_eq_setIntegral_sub hint τ]
  calc
    ∫ x, max (x - τ) 0 ∂μ
      = ∫ x in Set.Ioi τ, max (x - τ) 0 ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [Set.mem_Ioi, not_lt] at hx
        exact max_eq_right (sub_nonpos.mpr hx)
    _ = ∫ x in Set.Ioi τ, (x - τ) ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        exact max_eq_left (sub_nonneg.mpr (le_of_lt hx))

theorem setIntegral_survivalFun_Ioi_eq_Ioo (μ : Measure ℝ) {xStar : ℝ}
    (hEnd : rightEndpoint μ = (xStar : EReal)) (τ : ℝ) :
    ∫ u in Set.Ioi τ, survivalFun μ u = ∫ u in Set.Ioo τ xStar, survivalFun μ u := by
  have hcdf_one : cdf μ xStar = 1 := (rightEndpoint_le_coe_iff μ).mp hEnd.le
  have hzero : ∀ u, xStar ≤ u → survivalFun μ u = 0 := fun u hu ↦ by
    have h1 : cdf μ u = 1 :=
      le_antisymm (cdf_le_one μ u) (hcdf_one ▸ monotone_cdf μ hu)
    rw [survivalFun_def, h1, sub_self]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext u
  by_cases hτ : τ < u <;> by_cases hx : u < xStar
  · simp [hτ, hx]
  · have hge : xStar ≤ u := le_of_not_gt hx
    simp [hτ, hx, hzero u hge]
  · simp [hτ]
  · simp [hτ]

theorem expectation_pos_sub_eq_integral_survivalFun_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {xStar : ℝ} (hEnd : rightEndpoint μ = (xStar : EReal)) (τ : ℝ) :
    ∫ x, max (x - τ) 0 ∂μ = ∫ u in Set.Ioo τ xStar, survivalFun μ u :=
  (expectation_pos_sub_eq_integral_survivalFun μ hint τ).trans
    (setIntegral_survivalFun_Ioi_eq_Ioo μ hEnd τ)

theorem dpValue_rec_tailIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) :
    dpValue μ (n + 1) (k + 1) =
      dpValue μ n (k + 1) +
        ∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u := by
  rw [dpValue_succ_succ, dpThreshold_succ_succ,
    expectation_pos_sub_eq_integral_survivalFun μ hint]

theorem dpValue_rec_tailIntegral_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {xStar : ℝ} (hEnd : rightEndpoint μ = (xStar : EReal)) (n k : ℕ) :
    dpValue μ (n + 1) (k + 1) =
      dpValue μ n (k + 1) +
        ∫ u in Set.Ioo (dpThreshold μ (n + 1) (k + 1)) xStar, survivalFun μ u := by
  rw [dpValue_rec_tailIntegral μ hint, setIntegral_survivalFun_Ioi_eq_Ioo μ hEnd]

theorem dpThreshold_succ_rec (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) :
    dpThreshold μ (n + 2) (k + 1) =
      dpThreshold μ (n + 1) (k + 1) +
        (∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u) -
        (if k = 0 then 0 else ∫ u in Set.Ioi (dpThreshold μ (n + 1) k), survivalFun μ u) := by
  rw [dpThreshold_succ_succ, dpValue_rec_tailIntegral μ hint n k]
  cases k with
  | zero =>
      simp [dpThreshold_succ_succ]
  | succ k =>
      rw [dpValue_rec_tailIntegral μ hint n k, dpThreshold_succ_succ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      ring

end Papers.arxiv_2602_18756
