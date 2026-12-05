module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2603_02155.AuxiliaryLemmas
public import Papers.arxiv_2603_02155.Optimism
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Peeling Concentration and KL-UCB Regret Upper Bounds (Sections 4.2–4.3 & Appendix A.2)

Formalizes the regret upper-bound analysis of `arXiv:2603.02155v1`: deterministic pull-count
bounds ($I_1, J_1$), dyadic variance-peeling Freedman concentration ($I_1 + I_2$),
Azuma–Hoeffding concentration ($J_1 + J_2$), and Theorem 4.2 regret
upper bounds for Algorithm 1 (`KL-UCB`) under standard Lean axioms.

## Main declarations & source correspondence
- Deterministic pull sums:
  `Papers.arxiv_2603_02155.sum_inv_pullCount_le`, `sum_inv_sqrt_pullCount_le`.
- Freedman peeling:
  `expectedInvPullSum`, `measureReal_sum_expected_inv_pullCount_le`,
  `measureReal_sum_expected_inv_pullCount_le_succ`.
- Azuma–Hoeffding:
  `expectedInvSqrtPullSum`, `measureReal_sum_expected_inv_sqrt_pullCount_le`.
- Theorem 4.2:
  `thm_upperbound_fast`, `thm_upperbound_fast_logT`, `thm_upperbound_slow`, `thm_upperbound`,
  `thm_upperbound_high_reg`, `thm_upperbound_fast_calibrated`, `nonvacuous_thm_upperbound_fin9`.
-/

public section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
namespace Papers.arxiv_2603_02155
private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]
private lemma le_two_mul_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ 2 * Real.log (1 + x) := by
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by linarith [Real.add_one_le_exp (-(x / 2))]
  have hprod : 1 ≤ Real.exp (-(x / 2)) * (1 + x) := (show 1 ≤ (1 - x / 2) * (1 + x) by
    nlinarith).trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hm := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (x / 2))
  have hc : Real.exp (x / 2) * (Real.exp (-(x / 2)) * (1 + x)) = 1 + x := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hlog : x / 2 ≤ Real.log (1 + x) :=
    (Real.log_exp (x / 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by linarith))
  linarith
private lemma measureReal_of_inter_subset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E₁ E₂ G : Set Ω} {p₁ p₂ : ℝ} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hsub : E₁ ∩ E₂ ⊆ G) (hp₁ : 1 - p₁ ≤ μ.real E₁)
    (hp₂ : 1 - p₂ ≤ μ.real E₂) : 1 - (p₁ + p₂) ≤ μ.real G := by
  have hc₁ : μ.real E₁ᶜ ≤ p₁ := by rw [probReal_compl_eq_one_sub hE₁]; linarith
  have hc₂ : μ.real E₂ᶜ ≤ p₂ := by rw [probReal_compl_eq_one_sub hE₂]; linarith
  have hcompl : μ.real (E₁ ∩ E₂)ᶜ ≤ p₁ + p₂ := by
    rw [Set.compl_inter]; exact (measureReal_union_le _ _).trans (add_le_add hc₁ hc₂)
  rw [probReal_compl_eq_one_sub (hE₁.inter hE₂)] at hcompl
  exact (show 1 - (p₁ + p₂) ≤ μ.real (E₁ ∩ E₂) by linarith).trans (measureReal_mono hsub)
private lemma measurable_pullCountHist_u {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) : Measurable (pullCountHist a : Hist A t → ℕ) := by
  rw [show (pullCountHist a : Hist A t → ℕ) =
      fun h ↦ ∑ i : Fin t, if (h i).1 = a then 1 else 0 from funext (pullCountHist_def a)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
      measurable_const measurable_const
/-! ### Deterministic harmonic and inverse-square-root pull-count sums ($I_1$ and $J_1$) -/
section DeterministicPullSums
private lemma sum_range_inv_max_le : ∀ m : ℕ,
    (∑ i ∈ Finset.range (m + 1), (1 : ℝ) / (max i 1 : ℕ)) ≤ 1 + 2 * Real.log ((m : ℝ) + 1)
  | 0 => by simp
  | m + 1 => by
      have ih := sum_range_inv_max_le m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Finset.sum_range_succ,
        show (max (m + 1) 1 : ℕ) = m + 1 from Nat.max_eq_left (Nat.succ_pos m),
        Nat.cast_add, Nat.cast_one, show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring]
      have hstep : 1 / ((m : ℝ) + 1) ≤ 2 * (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) := by
        rw [← Real.log_div (by positivity) hm1.ne', show ((m : ℝ) + 2) / ((m : ℝ) + 1) =
          1 + 1 / ((m : ℝ) + 1) by field_simp [hm1.ne']; ring]
        exact le_two_mul_log_one_add (by positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm1.le)
      linarith
private lemma sum_range_inv_sqrt_max_le : ∀ m : ℕ,
    (∑ i ∈ Finset.range (m + 1), (1 : ℝ) / Real.sqrt (max i 1 : ℕ)) ≤ 1 + 2 * Real.sqrt (m : ℝ)
  | 0 => by simp
  | m + 1 => by
      have ih := sum_range_inv_sqrt_max_le m
      rw [Finset.sum_range_succ,
        show (max (m + 1) 1 : ℕ) = m + 1 from Nat.max_eq_left (Nat.succ_pos m),
        Nat.cast_add, Nat.cast_one]
      have hs1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hdiff : (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m : ℝ) + 1) + Real.sqrt (m : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
          Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
      have hstep : 1 / Real.sqrt ((m : ℝ) + 1) ≤
          2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) := (div_le_iff₀ hs1).mpr
        (by nlinarith [Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)])
      linarith
variable {A : Type*} [Fintype A] [DecidableEq A]
private lemma sum_onPolicy_pullCount_eq (g : ℕ → ℝ) : ∀ (T : ℕ) (ω : Hist A T),
    (∑ t : Fin T, g (pullCountHist (ω t).1 (prefixHist t.1 t.2.le ω))) =
      ∑ a : A, ∑ i ∈ Finset.range (pullCountHist a ω), g i
  | 0, _ => by simp
  | m + 1, ω => by
      let h : Hist A m := @Fin.init m (fun _ ↦ A × ℝ) ω
      let z : A × ℝ := ω (Fin.last m)
      have hω : ω = @Fin.snoc m (fun _ ↦ A × ℝ) h z :=
        (@Fin.snoc_init_self m (fun _ ↦ A × ℝ) ω).symm
      rw [Fin.sum_univ_castSucc, show (∑ i : Fin m, g (pullCountHist (ω i.castSucc).1
            (prefixHist i.castSucc.1 i.castSucc.2.le ω))) =
          ∑ i : Fin m, g (pullCountHist (h i).1 (prefixHist i.1 i.2.le h)) from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show ω i.castSucc = h i from rfl, show prefixHist i.castSucc.1 i.castSucc.2.le ω =
              prefixHist i.1 i.2.le h by funext j; simp only [prefixHist_apply]; rfl],
        show g (pullCountHist (ω (Fin.last m)).1
            (prefixHist (Fin.last m).1 (Fin.last m).2.le ω)) = g (pullCountHist z.1 h) by
          rw [show ω (Fin.last m) = z from rfl,
            show prefixHist (Fin.last m).1 (Fin.last m).2.le ω = h by
              funext j; simp only [prefixHist_apply]; rfl], sum_onPolicy_pullCount_eq g m h]
      have hrhs : ∀ a : A, (∑ i ∈ Finset.range (pullCountHist a ω), g i) =
          (∑ i ∈ Finset.range (pullCountHist a h), g i) +
            if z.1 = a then g (pullCountHist a h) else 0 := fun a ↦ by
        have hp : pullCountHist a ω = pullCountHist a h + if z.1 = a then 1 else 0 := by
          conv_lhs => rw [hω]; exact pullCountHist_snoc a h z
        rw [hp]; by_cases hza : z.1 = a <;> simp [hza, Finset.sum_range_succ]
      simp_rw [hrhs, Finset.sum_add_distrib]; simp
/-- Deterministic harmonic pull-count bound ($T \ge 2$):
$\sum_{t=1}^T \frac{1}{N_{t-1}(a_t) \vee 1} \le 4 |A| \log T$. -/
theorem sum_inv_pullCount_le {T : ℕ} (hT : 2 ≤ T) (ω : Hist A T) :
    ∑ t : Fin T, (1 : ℝ) / (max (pullCountHist (ω t).1 (prefixHist t.1 t.2.le ω)) 1 : ℕ) ≤
      4 * (Fintype.card A : ℝ) * Real.log T := by
  rw [sum_onPolicy_pullCount_eq (fun i : ℕ ↦ (1 : ℝ) / (max i 1 : ℕ)) T ω]
  have hlogT : (1 / 2 : ℝ) ≤ Real.log T := (Real.log_exp (1 / 2)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (exp_half_le_two.trans (by exact_mod_cast hT)))
  refine (Finset.sum_le_sum (g := fun _ ↦ 4 * Real.log T) fun a _ ↦ ?_).trans_eq (by simp; ring)
  rcases eq_zero_or_pos (pullCountHist a ω) with hn0 | hn_pos
  · rw [hn0]; simp only [Finset.range_zero, Finset.sum_empty]; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hle_T : (m : ℝ) + 1 ≤ T := by
      have h1 := pullCountHist_le a ω; rw [hm] at h1; exact_mod_cast h1
    rw [hm]; linarith [sum_range_inv_max_le m, Real.log_le_log (by positivity) hle_T]
/-- Deterministic inverse-square-root pull-count bound:
$\sum_{t=1}^T \frac{1}{\sqrt{N_{t-1}(a_t) \vee 1}} \le |A| + 2\sqrt{|A| T}$. -/
theorem sum_inv_sqrt_pullCount_le (T : ℕ) (ω : Hist A T) :
    ∑ t : Fin T,
        (1 : ℝ) / Real.sqrt (max (pullCountHist (ω t).1 (prefixHist t.1 t.2.le ω)) 1 : ℕ) ≤
      (Fintype.card A : ℝ) + 2 * Real.sqrt ((Fintype.card A : ℝ) * T) := by
  rw [sum_onPolicy_pullCount_eq (fun i : ℕ ↦ (1 : ℝ) / Real.sqrt (max i 1 : ℕ)) T ω]
  have hper_arm : ∀ a : A, (∑ i ∈ Finset.range (pullCountHist a ω),
      (1 : ℝ) / Real.sqrt (max i 1 : ℕ)) ≤ 1 + 2 * Real.sqrt (pullCountHist a ω : ℝ) := fun a ↦ by
    rcases eq_zero_or_pos (pullCountHist a ω) with hn0 | hn_pos
    · rw [hn0]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [hm]; linarith [sum_range_inv_sqrt_max_le m,
        Real.sqrt_le_sqrt (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith)]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ ↦ (1 : ℝ)) (fun a ↦ Real.sqrt (pullCountHist a ω : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsq
  simp_rw [show ∀ a : A, Real.sqrt (pullCountHist a ω : ℝ) ^ 2 = (pullCountHist a ω : ℝ) from
    fun a ↦ Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_sum, sum_pullCountHist ω] at hsq
  have hcs := Real.le_sqrt_of_sq_le hsq
  refine (Finset.sum_le_sum fun a _ ↦ hper_arm a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; linarith
end DeterministicPullSums
/-! ### Martingale difference structure for $[0, 1]$-valued predictable action weights -/
section StepActionMDS
variable {A : Type*} [Fintype A] [MeasurableSpace A]
private noncomputable def stepPolicyMean (alg : BanditAlg A) (t : ℕ) (w : Hist A t → A → ℝ)
    (h : Hist A t) : ℝ := ∑ a : A, (alg.policy t h a).toReal * w h a
private noncomputable def stepCenteredDiff (alg : BanditAlg A) (t : ℕ) (w : Hist A t → A → ℝ)
    (h' : Hist A (t + 1)) : ℝ :=
  let h : Hist A t := @Fin.init t (fun _ ↦ A × ℝ) h'
  stepPolicyMean alg t w h - w h (h' (Fin.last t)).1
private noncomputable def stepDiffAt (alg : BanditAlg A) (T : ℕ)
    (w : (t : ℕ) → Hist A t → A → ℝ) (t : ℕ) (ω : Hist A T) : ℝ :=
  if ht : t < T then stepCenteredDiff alg t (w t) (prefixHist (t + 1) ht ω) else 0
private def freedmanGoodSet (alg : BanditAlg A) (T : ℕ) (w : (t : ℕ) → Hist A t → A → ℝ)
    (v δ : ℝ) : Set (Hist A T) :=
  {ω | ∑ t ∈ Finset.range T, stepDiffAt alg T w t ω ≤
    Real.sqrt (2 * v * Real.log (1 / δ)) + (2 / 3) * Real.log (1 / δ)}
private lemma stepPolicyMean_mem_Icc (alg : BanditAlg A) (t : ℕ) {w : Hist A t → A → ℝ}
    (hw : ∀ h a, 0 ≤ w h a ∧ w h a ≤ 1) (h : Hist A t) :
    0 ≤ stepPolicyMean alg t w h ∧ stepPolicyMean alg t w h ≤ 1 :=
  ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw h a).1,
    (Finset.sum_le_sum (g := fun a ↦ (alg.policy t h a).toReal * 1) fun a _ ↦
      mul_le_mul_of_nonneg_left (hw h a).2 ENNReal.toReal_nonneg).trans_eq
      (by simp [sum_toReal_pmf])⟩
private lemma abs_stepCenteredDiff_le_one (alg : BanditAlg A) (t : ℕ) {w : Hist A t → A → ℝ}
    (hw : ∀ h a, 0 ≤ w h a ∧ w h a ≤ 1) (h' : Hist A (t + 1)) :
    |stepCenteredDiff alg t w h'| ≤ 1 := by
  let h : Hist A t := @Fin.init t (fun _ ↦ A × ℝ) h'
  have hm := stepPolicyMean_mem_Icc alg t hw h
  have hwz := hw h (h' (Fin.last t)).1
  exact abs_le.mpr ⟨by dsimp [stepCenteredDiff]; linarith, by dsimp [stepCenteredDiff]; linarith⟩
private lemma measurable_stepPolicyMean (alg : BanditAlg A) (t : ℕ) {w : Hist A t → A → ℝ}
    (hw_meas : ∀ a : A, Measurable (fun h : Hist A t ↦ w h a)) :
    Measurable (stepPolicyMean alg t w) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (ENNReal.measurable_toReal.comp (alg.measurable_policy t a)).mul (hw_meas a)
private lemma stepCenteredDiff_histSnocEquiv (alg : BanditAlg A) (t : ℕ) (w : Hist A t → A → ℝ)
    (h : Hist A t) (z : A × ℝ) :
    stepCenteredDiff alg t w (histSnocEquiv A t (h, z)) = stepPolicyMean alg t w h - w h z.1 := by
  simp only [stepCenteredDiff, histSnocEquiv_apply, @Fin.init_snoc t (fun _ ↦ A × ℝ) z h,
    @Fin.snoc_last t (fun _ ↦ A × ℝ) z h]
private lemma stepCenteredDiff_prefixHist (alg : BanditAlg A) {t T : ℕ} (ht : t < T)
    (w : Hist A t → A → ℝ) (ω : Hist A T) :
    stepCenteredDiff alg t w (prefixHist (t + 1) ht ω) =
      stepPolicyMean alg t w (prefixHist t ht.le ω) - w (prefixHist t ht.le ω) (ω ⟨t, ht⟩).1 := by
  simp only [stepCenteredDiff,
    show @Fin.init t (fun _ ↦ A × ℝ) (prefixHist (t + 1) ht ω) = prefixHist t ht.le ω by
      funext j; simp only [Fin.init, prefixHist_apply]; rfl,
    show prefixHist (t + 1) ht ω (Fin.last t) = ω ⟨t, ht⟩ by simp only [prefixHist_apply]; rfl]
variable [MeasurableSingletonClass A]
private lemma measurable_stepCenteredDiff (alg : BanditAlg A) (t : ℕ) {w : Hist A t → A → ℝ}
    (hw_meas : ∀ a : A, Measurable (fun h : Hist A t ↦ w h a)) :
    Measurable (stepCenteredDiff alg t w) := by
  classical
  have hm_init : Measurable (fun h' : Hist A (t + 1) ↦ @Fin.init t (fun _ ↦ A × ℝ) h') :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
  have hm_eval : Measurable (fun h' : Hist A (t + 1) ↦
      w (@Fin.init t (fun _ ↦ A × ℝ) h') (h' (Fin.last t)).1) := by
    rw [show (fun h' : Hist A (t + 1) ↦ w (@Fin.init t (fun _ ↦ A × ℝ) h') (h' (Fin.last t)).1) =
        fun h' ↦ ∑ a : A, if (h' (Fin.last t)).1 = a then
          w (@Fin.init t (fun _ ↦ A × ℝ) h') a else 0 by funext h'; simp]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
      ((measurable_fst.comp (measurable_pi_apply (Fin.last t))) (measurableSet_singleton a))
      ((hw_meas a).comp hm_init) measurable_const
  exact ((measurable_stepPolicyMean alg t hw_meas).comp hm_init).sub hm_eval
private lemma stepDiffAt_mds (env : BanditEnv A) (alg : BanditAlg A) (T : ℕ)
    (w : (t : ℕ) → Hist A t → A → ℝ)
    (hw_meas : ∀ t (a : A), Measurable (fun h : Hist A t ↦ w t h a))
    (hw_bdd : ∀ t (h : Hist A t) a, 0 ≤ w t h a ∧ w t h a ≤ 1) :
    (∀ t < T, StronglyMeasurable[trajFiltration A T (t + 1)] (stepDiffAt alg T w t)) ∧
      (∀ t < T, (trajMeasure env alg T)[stepDiffAt alg T w t | trajFiltration A T t]
          =ᵐ[trajMeasure env alg T] 0) ∧
      (∀ t < T, ∀ᵐ ω ∂(trajMeasure env alg T), |stepDiffAt alg T w t ω| ≤ 1) ∧
      Measurable (fun ω : Hist A T ↦ ∑ t ∈ Finset.range T, stepDiffAt alg T w t ω) := by
  have hfun : ∀ {t : ℕ} (ht : t < T), stepDiffAt alg T w t =
      fun ω ↦ stepCenteredDiff alg t (w t) (prefixHist (t + 1) ht ω) := fun ht ↦ by
    funext ω; simp [stepDiffAt, ht]
  refine ⟨fun t ht ↦ hfun ht ▸ stronglyMeasurable_trajFiltration_of_prefixHist ht
      (measurable_stepCenteredDiff alg t (hw_meas t)), fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rw [hfun ht]
    have hm := measurable_stepCenteredDiff alg t (hw_meas t)
    have hint : Integrable (stepCenteredDiff alg t (w t)) (trajMeasure env alg (t + 1)) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun h' ↦ by
        simpa [Real.norm_eq_abs] using abs_stepCenteredDiff_le_one alg t (hw_bdd t) h')
    refine condExp_trajFiltration_step env alg ht hm hint (f := fun _ ↦ 0) measurable_const
      fun h ↦ ?_
    simp_rw [stepCenteredDiff_histSnocEquiv]
    rw [integral_stepKernel_fst env alg t h (fun a ↦ stepPolicyMean alg t (w t) h - w t h a)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
    exact sub_self _
  · exact ae_of_all _ fun ω ↦ by
      simp only [stepDiffAt, ht, ↓reduceDIte]; exact abs_stepCenteredDiff_le_one alg t (hw_bdd t) _
  · refine Finset.measurable_sum (Finset.range T) fun t ht ↦ hfun (Finset.mem_range.mp ht) ▸
      (measurable_stepCenteredDiff alg t (hw_meas t)).comp
        (measurable_prefixHist (Finset.mem_range.mp ht))
private lemma freedman_stepDiffAt (env : BanditEnv A) (alg : BanditAlg A) (T : ℕ)
    (w : (t : ℕ) → Hist A t → A → ℝ) {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hw_meas : ∀ t (a : A), Measurable (fun h : Hist A t ↦ w t h a))
    (hw_bdd : ∀ t (h : Hist A t) a, 0 ≤ w t h a ∧ w t h a ≤ 1)
    (hvar : ∀ ω : Hist A T, (∑ t ∈ Finset.range T,
      if ht : t < T then stepPolicyMean alg t (w t) (prefixHist t ht.le ω) else 0) ≤ v) :
    MeasurableSet (freedmanGoodSet alg T w v δ) ∧
      (trajMeasure env alg T).real (freedmanGoodSet alg T w v δ)ᶜ ≤ δ := by
  let μ := trajMeasure env alg T
  rcases stepDiffAt_mds env alg T w hw_meas hw_bdd with ⟨hx_meas, hx_zero, hx_bdd, hsum_meas⟩
  have hmeas_set : MeasurableSet (freedmanGoodSet alg T w v δ) := measurableSet_le hsum_meas
    (measurable_const (a := Real.sqrt (2 * v * Real.log (1 / δ)) + (2 / 3) * Real.log (1 / δ)))
  refine ⟨hmeas_set, ?_⟩
  have hx_var : ∀ᵐ ω ∂μ, (∑ t ∈ Finset.range T,
      μ[fun ω' ↦ (stepDiffAt alg T w t ω') ^ 2 | trajFiltration A T t] ω) ≤ v := by
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T,
        μ[fun ω' ↦ (stepDiffAt alg T w t ω') ^ 2 | trajFiltration A T t] ω ≤
          if ht : t < T then stepPolicyMean alg t (w t) (prefixHist t ht.le ω) else 0 := by
      refine (Filter.eventually_all_finset (Finset.range T)).mpr fun t ht ↦ ?_
      have ht' : t < T := Finset.mem_range.mp ht
      let g : Hist A (t + 1) → ℝ := fun h' ↦ (stepCenteredDiff alg t (w t) h') ^ 2
      let f : Hist A t → ℝ := fun h ↦
        (∑ a : A, (alg.policy t h a).toReal * (w t h a) ^ 2) - (stepPolicyMean alg t (w t) h) ^ 2
      have hg_meas : Measurable g := (measurable_stepCenteredDiff alg t (hw_meas t)).pow_const 2
      have hg_int : Integrable g (trajMeasure env alg (t + 1)) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun h' ↦ by
          have habs := abs_stepCenteredDiff_le_one alg t (hw_bdd t) h'
          have hsq : |stepCenteredDiff alg t (w t) h' ^ 2| ≤ 1 := by
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp habs]
          simpa [g, Real.norm_eq_abs] using hsq)
      have hf_meas : Measurable f :=
        (Finset.measurable_sum Finset.univ fun a _ ↦
          (ENNReal.measurable_toReal.comp (alg.measurable_policy t a)).mul
            ((hw_meas t a).pow_const 2)).sub
          ((measurable_stepPolicyMean alg t (hw_meas t)).pow_const 2)
      have hce := condExp_trajFiltration_step env alg ht' hg_meas hg_int hf_meas fun h ↦ by
        dsimp only [g]; simp_rw [stepCenteredDiff_histSnocEquiv]
        rw [integral_stepKernel_fst env alg t h
          (fun a ↦ (stepPolicyMean alg t (w t) h - w t h a) ^ 2)]
        simp_rw [show ∀ a : A, (alg.policy t h a).toReal *
            (stepPolicyMean alg t (w t) h - w t h a) ^ 2 =
          (alg.policy t h a).toReal * (stepPolicyMean alg t (w t) h) ^ 2 -
            2 * stepPolicyMean alg t (w t) h * ((alg.policy t h a).toReal * w t h a) +
            (alg.policy t h a).toReal * (w t h a) ^ 2 from fun _ ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, sum_toReal_pmf, one_mul]
        dsimp only [f, stepPolicyMean]; ring
      rw [show (fun ω' ↦ (stepDiffAt alg T w t ω') ^ 2) =
          fun ω' ↦ g (prefixHist (t + 1) ht' ω') by funext ω'; simp [stepDiffAt, ht', g]]
      filter_upwards [hce] with ω hω
      rw [hω]; simp only [ht', ↓reduceDIte]
      exact (sub_le_self _ (sq_nonneg _)).trans (Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [hw_bdd t (prefixHist t ht'.le ω) a])
          ENNReal.toReal_nonneg)
    filter_upwards [hall] with ω hω using (Finset.sum_le_sum hω).trans (hvar ω)
  have hfr := freedman_ineq_mds (μ := μ) zero_lt_one hv hδ hx_meas hx_zero hx_bdd hx_var
  rw [show (2 / 3 : ℝ) * 1 * Real.log (1 / δ) = (2 / 3) * Real.log (1 / δ) by ring] at hfr
  change 1 - δ ≤ μ.real (freedmanGoodSet alg T w v δ) at hfr
  rw [probReal_compl_eq_one_sub hmeas_set]; linarith
end StepActionMDS
/-! ### Expected inverse pull-count concentration via Freedman dyadic peeling ($I_1 + I_2$) -/
section PeelingFreedman
private lemma sum_ite_prefixSum_le {y : ℕ → ℝ} (hy : ∀ t, 0 ≤ y t) {B : ℝ} (hB : 0 ≤ B) :
    ∀ n : ℕ, (∑ t ∈ Finset.range n, if (∑ s ∈ Finset.range (t + 1), y s) ≤ B then y t else 0) ≤ B
  | 0 => by simp [hB]
  | n + 1 => by
      by_cases hcn : (∑ s ∈ Finset.range (n + 1), y s) ≤ B
      · rw [Finset.sum_congr rfl fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd
          ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp ht)))
            fun s _ _ ↦ hy s).trans hcn) hnot]; exact hcn
      · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hcn, add_zero]
        exact sum_ite_prefixSum_le hy hB n
private lemma exists_pow_two_Icc_of_one_le {S : ℝ} (hS1 : 1 ≤ S) : ∀ {C : ℕ}, 1 ≤ C →
    S ≤ (2 : ℝ) ^ C → ∃ i ∈ Finset.Icc 1 C, S ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ 2 * S
  | 0, hC, _ => absurd hC (by decide)
  | 1, _, hSC => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hSC, by linarith⟩
  | k + 2, _, hSC => by
      by_cases hle : S ≤ (2 : ℝ) ^ (k + 1)
      · obtain ⟨i, hi, h1, h2⟩ := exists_pow_two_Icc_of_one_le hS1 (Nat.succ_pos k) hle
        exact ⟨i, Finset.Icc_subset_Icc_right (Nat.le_succ _) hi, h1, h2⟩
      · refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hSC, ?_⟩
        rw [pow_succ']; linarith [lt_of_not_ge hle]
variable {A : Type*} [DecidableEq A]
private noncomputable def invPullWeight (t : ℕ) (h : Hist A t) (a : A) : ℝ :=
  (1 : ℝ) / (max (pullCountHist a h) 1 : ℕ)
private lemma invPullWeight_mem_Icc (t : ℕ) (h : Hist A t) (a : A) :
    0 ≤ invPullWeight t h a ∧ invPullWeight t h a ≤ 1 :=
  ⟨by dsimp [invPullWeight]; positivity,
    div_le_one_of_le₀ (by exact_mod_cast le_max_right _ _) (by positivity)⟩
variable [MeasurableSpace A]
private lemma measurable_invPullWeight [MeasurableSingletonClass A] (t : ℕ) (a : A) :
    Measurable (fun h : Hist A t ↦ invPullWeight t h a) :=
  measurable_const.div ((measurable_of_countable (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ))).comp
    (measurable_pullCountHist_u a))
variable [Fintype A]
/-- Cumulative expected inverse pull count along $\omega \in \mathrm{Hist}\,A\,T$. -/
noncomputable def expectedInvPullSum (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) : ℝ :=
  ∑ t : Fin T, ∑ a : A, (alg.policy t.1 (prefixHist t.1 t.2.le ω) a).toReal *
    ((1 : ℝ) / (max (pullCountHist a (prefixHist t.1 t.2.le ω)) 1 : ℕ))
lemma expectedInvPullSum_def (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) :
    expectedInvPullSum alg T ω = ∑ t : Fin T, ∑ a : A,
      (alg.policy t.1 (prefixHist t.1 t.2.le ω) a).toReal *
        ((1 : ℝ) / (max (pullCountHist a (prefixHist t.1 t.2.le ω)) 1 : ℕ)) := by rfl
@[simp] lemma expectedInvPullSum_zero (alg : BanditAlg A) (ω : Hist A 0) :
    expectedInvPullSum alg 0 ω = 0 := by simp [expectedInvPullSum]

private noncomputable def cumStepInvPull (alg : BanditAlg A) (t : ℕ) (h : Hist A t) : ℝ :=
  ∑ s : Fin (t + 1),
    stepPolicyMean alg s.1 (invPullWeight s.1) (prefixHist s.1 (Nat.lt_succ_iff.mp s.2) h)
private noncomputable def stepInvPullAt (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) (s : ℕ) : ℝ :=
  if hs : s < T then stepPolicyMean alg s (invPullWeight s) (prefixHist s hs.le ω) else 0
private noncomputable def peelWeight (alg : BanditAlg A) (i t : ℕ) (h : Hist A t) (a : A) : ℝ :=
  if cumStepInvPull alg t h ≤ (2 : ℝ) ^ i then invPullWeight t h a else 0
private lemma stepInvPullAt_nonneg (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) (s : ℕ) :
    0 ≤ stepInvPullAt alg T ω s := by
  dsimp [stepInvPullAt]; split_ifs with hs
  exacts [(stepPolicyMean_mem_Icc alg s (invPullWeight_mem_Icc s) _).1, le_rfl]
private lemma cumStepInvPull_prefixHist (alg : BanditAlg A) {t T : ℕ} (ht : t < T)
    (ω : Hist A T) : cumStepInvPull alg t (prefixHist t ht.le ω) =
      ∑ s ∈ Finset.range (t + 1), stepInvPullAt alg T ω s := by
  rw [cumStepInvPull, ← Fin.sum_univ_eq_sum_range (stepInvPullAt alg T ω)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [prefixHist_comp (Nat.lt_succ_iff.mp s.2) ht.le ω]
  simp [stepInvPullAt, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) ht]
variable [MeasurableSingletonClass A]

/-- Measurability of `expectedInvPullSum alg T` on `Hist A T`. -/
theorem measurable_expectedInvPullSum (alg : BanditAlg A) (T : ℕ) :
    Measurable (expectedInvPullSum alg T) := by
  rw [show expectedInvPullSum alg T = fun ω : Hist A T ↦
      ∑ t : Fin T, stepPolicyMean alg t.1 (invPullWeight t.1) (prefixHist t.1 t.2.le ω) from
    funext (expectedInvPullSum_def alg T)]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (measurable_stepPolicyMean alg t.1 (measurable_invPullWeight t.1)).comp
      (measurable_prefixHist t.2.le)

/-- High-probability Freedman peeling concentration on cumulative expected inverse pull counts:
for $T \ge 2$ and $\delta > 0$, with probability at least $1 - \delta$,
$\sum_{t=1}^T \mathbb{E}_{a \sim \pi_t}[1 / (N_{t-1}(a) \vee 1)] \le
8 |A| \log T + 6 \log(\lceil \log_2 T \rceil / \delta)$. -/
theorem measureReal_sum_expected_inv_pullCount_le (env : BanditEnv A) (alg : BanditAlg A)
    {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (trajMeasure env alg T).real {ω | expectedInvPullSum alg T ω ≤
      8 * (Fintype.card A : ℝ) * Real.log T + 6 * Real.log ((Nat.clog 2 T : ℝ) / δ)} := by
  let μ := trajMeasure env alg T
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ (0 : ℝ)).trans measureReal_nonneg
  let C : ℕ := Nat.clog 2 T
  have hC_ge1 : 1 ≤ C := (show Nat.clog 2 2 = 1 by decide) ▸ Nat.clog_mono_right 2 hT
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC_ge1
  have hT_le_pow : (T : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) T
  let δi : ℝ := δ / (C : ℝ)
  have hδi_pos : 0 < δi := div_pos hδ hC_pos
  have hinv_δi : 1 / δi = (C : ℝ) / δ := by dsimp [δi]; field_simp [hδ.ne', hC_pos.ne']
  let L : ℝ := Real.log ((C : ℝ) / δ)
  have hL_pos : 0 < L :=
    Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith [Nat.one_le_cast (α := ℝ).mpr hC_ge1]))
  have hpeel : ∀ i : ℕ, MeasurableSet (freedmanGoodSet alg T (peelWeight alg i) ((2 : ℝ) ^ i) δi) ∧
      μ.real (freedmanGoodSet alg T (peelWeight alg i) ((2 : ℝ) ^ i) δi)ᶜ ≤ δi := fun i ↦ by
    refine freedman_stepDiffAt env alg T (peelWeight alg i) (by positivity) hδi_pos
      (fun t a ↦ Measurable.ite (measurableSet_le (Finset.measurable_sum Finset.univ fun s _ ↦
          (measurable_stepPolicyMean alg s.1 (measurable_invPullWeight s.1)).comp
            (measurable_prefixHist (Nat.lt_succ_iff.mp s.2))) measurable_const)
        (measurable_invPullWeight t a) measurable_const)
      (fun t h a ↦ by
        simp only [peelWeight]; split_ifs
        exacts [invPullWeight_mem_Icc t h a, ⟨le_rfl, zero_le_one⟩]) fun ω ↦ ?_
    refine (Finset.sum_le_sum (g := fun t ↦
        if (∑ s ∈ Finset.range (t + 1), stepInvPullAt alg T ω s) ≤ (2 : ℝ) ^ i then
          stepInvPullAt alg T ω t else 0) fun t ht ↦ ?_).trans
      (sum_ite_prefixSum_le (stepInvPullAt_nonneg alg T ω) (by positivity) T)
    have ht' : t < T := Finset.mem_range.mp ht
    simp only [ht', ↓reduceDIte]
    by_cases hc : cumStepInvPull alg t (prefixHist t ht'.le ω) ≤ (2 : ℝ) ^ i
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ((cumStepInvPull_prefixHist alg ht' ω) ▸ hc) hnot]
      simp [stepInvPullAt, ht', stepPolicyMean, peelWeight, hc]
    · rw [ite_eq_right_iff.mpr fun hle ↦
        absurd ((cumStepInvPull_prefixHist alg ht' ω).symm ▸ hle) hc]
      simp [stepPolicyMean, peelWeight, hc]
  let goodAll : Set (Hist A T) :=
    ⋂ i ∈ Finset.Icc 1 C, freedmanGoodSet alg T (peelWeight alg i) ((2 : ℝ) ^ i) δi
  have hgoodAll_meas : MeasurableSet goodAll :=
    Finset.measurableSet_biInter (Finset.Icc 1 C) fun i _ ↦ (hpeel i).1
  have hgoodAll_compl : μ.real goodAllᶜ ≤ δ := by
    rw [show goodAllᶜ = ⋃ i ∈ Finset.Icc 1 C,
        (freedmanGoodSet alg T (peelWeight alg i) ((2 : ℝ) ^ i) δi)ᶜ by simp [goodAll]]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ δi) fun i _ ↦ (hpeel i).2).trans_eq ?_)
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    dsimp [δi]; field_simp [hC_pos.ne']
  have hgoodAll_prob : 1 - δ ≤ μ.real goodAll := by
    rw [probReal_compl_eq_one_sub hgoodAll_meas] at hgoodAll_compl; linarith
  refine hgoodAll_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  let S : ℝ := expectedInvPullSum alg T ω
  have hS_eq : S = ∑ t ∈ Finset.range T, stepInvPullAt alg T ω t := by
    dsimp only [S]; rw [expectedInvPullSum_def, ← Fin.sum_univ_eq_sum_range (stepInvPullAt alg T ω)]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [stepInvPullAt, t.2, stepPolicyMean, invPullWeight]
  have hS_ge1 : 1 ≤ S := by
    rw [hS_eq]; have h0T : 0 < T := by omega
    exact (show stepInvPullAt alg T ω 0 = 1 by
      simp [stepInvPullAt, h0T, stepPolicyMean, invPullWeight, sum_toReal_pmf]).symm.trans_le
      (Finset.single_le_sum (fun t _ ↦ stepInvPullAt_nonneg alg T ω t) (Finset.mem_range.mpr h0T))
  have hS_le_T : S ≤ (T : ℝ) := by
    rw [hS_eq]; refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ ?_).trans (by simp)
    have ht' : t < T := Finset.mem_range.mp ht
    simpa [stepInvPullAt, ht'] using (stepPolicyMean_mem_Icc alg t (invPullWeight_mem_Icc t) _).2
  obtain ⟨i, hi_mem, hS_le_pow, hpow_le_2S⟩ :=
    exists_pow_two_Icc_of_one_le hS_ge1 hC_ge1 (hS_le_T.trans hT_le_pow)
  have hωi : ∑ t ∈ Finset.range T, stepDiffAt alg T (peelWeight alg i) t ω ≤
      Real.sqrt (2 * (2 : ℝ) ^ i * L) + (2 / 3) * L := by
    have h := (Set.mem_iInter₂.mp hω) i hi_mem; dsimp [freedmanGoodSet] at h; rwa [hinv_δi] at h
  let R := ∑ t : Fin T, (1 : ℝ) / (max (pullCountHist (ω t).1 (prefixHist t.1 t.2.le ω)) 1 : ℕ)
  have hR_le : R ≤ 4 * (Fintype.card A : ℝ) * Real.log T := sum_inv_pullCount_le hT ω
  have hsum_x_eq : (∑ t ∈ Finset.range T, stepDiffAt alg T (peelWeight alg i) t ω) = S - R := by
    rw [hS_eq, show R = ∑ t ∈ Finset.range T,
        if ht : t < T then invPullWeight t (prefixHist t ht.le ω) (ω ⟨t, ht⟩).1 else 0 by
      dsimp only [R]; rw [← Fin.sum_univ_eq_sum_range (fun t ↦
        if ht : t < T then invPullWeight t (prefixHist t ht.le ω) (ω ⟨t, ht⟩).1 else 0)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2, invPullWeight], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t < T := Finset.mem_range.mp ht
    have hcum_le : cumStepInvPull alg t (prefixHist t ht'.le ω) ≤ (2 : ℝ) ^ i := by
      rw [cumStepInvPull_prefixHist alg ht' ω]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht')
        fun s _ _ ↦ stepInvPullAt_nonneg alg T ω s).trans (hS_eq ▸ hS_le_pow)
    simp only [stepDiffAt, ht', ↓reduceDIte, stepCenteredDiff_prefixHist]
    rw [show stepPolicyMean alg t (peelWeight alg i t) (prefixHist t ht'.le ω) =
          stepInvPullAt alg T ω t by simp [stepPolicyMean, peelWeight, hcum_le, stepInvPullAt, ht'],
      show peelWeight alg i t (prefixHist t ht'.le ω) (ω ⟨t, ht'⟩).1 =
          invPullWeight t (prefixHist t ht'.le ω) (ω ⟨t, ht'⟩).1 by simp [peelWeight, hcum_le]]
  rw [hsum_x_eq] at hωi
  have hsqrt_le : Real.sqrt (2 * (2 : ℝ) ^ i * L) ≤ Real.sqrt (4 * L) * Real.sqrt S :=
    (Real.sqrt_le_sqrt (show 2 * (2 : ℝ) ^ i * L ≤ (4 * L) * S by nlinarith)).trans_eq
      (Real.sqrt_mul (by positivity) S)
  have hS_solved : S ≤ Real.sqrt (4 * L) ^ 2 + 2 * (R + (2 / 3) * L) := by
    nlinarith [sq_nonneg (Real.sqrt (4 * L) - Real.sqrt S), Real.sq_sqrt (by linarith : 0 ≤ S)]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 4 * L)] at hS_solved
  change S ≤ 8 * (Fintype.card A : ℝ) * Real.log T + 6 * L; linarith

/-- Extension of `measureReal_sum_expected_inv_pullCount_le` to all horizons $T \ge 1$ (including
$T = 1$, where `expectedInvPullSum alg 1 ω = 1`). -/
theorem measureReal_sum_expected_inv_pullCount_le_succ [Nonempty A] (env : BanditEnv A)
    (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (trajMeasure env alg T).real {ω | expectedInvPullSum alg T ω ≤
      8 * (Fintype.card A : ℝ) * Real.log ((T : ℝ) + 1) +
        6 * Real.log ((max (Nat.clog 2 T) 1 : ℝ) / δ)} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ (0 : ℝ)).trans measureReal_nonneg
  have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
  rcases eq_or_lt_of_le hT with rfl | hT2
  · have huniv : {ω : Hist A 1 | expectedInvPullSum alg 1 ω ≤
        8 * (Fintype.card A : ℝ) * Real.log (((1 : ℕ) : ℝ) + 1) +
          6 * Real.log ((max (Nat.clog 2 1) 1 : ℝ) / δ)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1 : expectedInvPullSum alg 1 ω = 1 := by
        rw [expectedInvPullSum_def, Fin.sum_univ_one]
        have hterm : ∀ a : A, (alg.policy 0 (prefixHist 0 (by omega : 0 ≤ 1) ω) a).toReal *
            ((1 : ℝ) / (max (pullCountHist a (prefixHist 0 (by omega : 0 ≤ 1) ω)) 1 : ℕ)) =
            (alg.policy 0 (prefixHist 0 (by omega : 0 ≤ 1) ω) a).toReal := fun a ↦ by
          have hp0 : pullCountHist a (prefixHist 0 (by omega : 0 ≤ 1) ω) = 0 := by
            rw [pullCountHist_def]; simp
          rw [hp0, Nat.zero_max, Nat.cast_one, div_one, mul_one]
        simp_rw [Fin.val_zero]
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
        exact sum_toReal_pmf _
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (((1 : ℕ) : ℝ) + 1) := by
        push_cast; norm_num
        exact (Real.log_exp (1 / 2)).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) exp_half_le_two)
      have hK1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
      have hclog_nn : 0 ≤ Real.log ((max (Nat.clog 2 1 : ℝ) 1) / δ) := by
        have hm : (max (Nat.clog 2 1 : ℝ) 1) = 1 := max_eq_right (by norm_num)
        rw [hm]
        exact Real.log_nonneg ((one_le_div hδ).mpr hδ_lt1.le)
      rw [h1]; nlinarith
    rw [huniv, probReal_univ]; linarith
  · refine (measureReal_sum_expected_inv_pullCount_le env alg hT2 hδ).trans
      (measureReal_mono fun ω hω ↦ ?_)
    change expectedInvPullSum alg T ω ≤ _ at hω ⊢
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_le_log hT_pos (by linarith)
    have hC1 : (1 : ℝ) ≤ Nat.clog 2 T := Nat.one_le_cast.mpr
      ((show Nat.clog 2 2 = 1 by decide) ▸ Nat.clog_mono_right 2 hT2)
    rw [max_eq_left hC1]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
end PeelingFreedman
/-! ### Expected inverse-square-root pull-count concentration via Azuma–Hoeffding ($J_1 + J_2$) -/
section AzumaPullSum
variable {A : Type*} [DecidableEq A]
private noncomputable def invSqrtPullWeight (t : ℕ) (h : Hist A t) (a : A) : ℝ :=
  (1 : ℝ) / Real.sqrt (max (pullCountHist a h) 1 : ℕ)
private lemma invSqrtPullWeight_mem_Icc (t : ℕ) (h : Hist A t) (a : A) :
    0 ≤ invSqrtPullWeight t h a ∧ invSqrtPullWeight t h a ≤ 1 :=
  ⟨by dsimp [invSqrtPullWeight]; positivity, div_le_one_of_le₀
    (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right _ _)))
    (by positivity)⟩
variable [MeasurableSpace A]
private lemma measurable_invSqrtPullWeight [MeasurableSingletonClass A] (t : ℕ) (a : A) :
    Measurable (fun h : Hist A t ↦ invSqrtPullWeight t h a) :=
  measurable_const.div (Real.continuous_sqrt.measurable.comp
    ((measurable_of_countable (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ))).comp
      (measurable_pullCountHist_u a)))
variable [Fintype A]
/-- Cumulative expected inverse-square-root pull count along $\omega \in \mathrm{Hist}\,A\,T$. -/
noncomputable def expectedInvSqrtPullSum (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) : ℝ :=
  ∑ t : Fin T, ∑ a : A, (alg.policy t.1 (prefixHist t.1 t.2.le ω) a).toReal *
    ((1 : ℝ) / Real.sqrt (max (pullCountHist a (prefixHist t.1 t.2.le ω)) 1 : ℕ))
lemma expectedInvSqrtPullSum_def (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) :
    expectedInvSqrtPullSum alg T ω = ∑ t : Fin T, ∑ a : A,
      (alg.policy t.1 (prefixHist t.1 t.2.le ω) a).toReal *
        ((1 : ℝ) / Real.sqrt (max (pullCountHist a (prefixHist t.1 t.2.le ω)) 1 : ℕ)) := by rfl
@[simp] lemma expectedInvSqrtPullSum_zero (alg : BanditAlg A) (ω : Hist A 0) :
    expectedInvSqrtPullSum alg 0 ω = 0 := by simp [expectedInvSqrtPullSum]
variable [MeasurableSingletonClass A]
/-- Measurability of `expectedInvSqrtPullSum alg T` on `Hist A T`. -/
theorem measurable_expectedInvSqrtPullSum (alg : BanditAlg A) (T : ℕ) :
    Measurable (expectedInvSqrtPullSum alg T) := by
  rw [show expectedInvSqrtPullSum alg T = fun ω : Hist A T ↦
      ∑ t : Fin T, stepPolicyMean alg t.1 (invSqrtPullWeight t.1) (prefixHist t.1 t.2.le ω) from
    funext (expectedInvSqrtPullSum_def alg T)]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (measurable_stepPolicyMean alg t.1 (measurable_invSqrtPullWeight t.1)).comp
      (measurable_prefixHist t.2.le)
/-- High-probability Azuma–Hoeffding bound on cumulative expected inverse-square-root pull counts
($1 - \delta$). -/
theorem measureReal_sum_expected_inv_sqrt_pullCount_le (env : BanditEnv A) (alg : BanditAlg A)
    (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (trajMeasure env alg T).real {ω | expectedInvSqrtPullSum alg T ω ≤
      (Fintype.card A : ℝ) + 2 * Real.sqrt ((Fintype.card A : ℝ) * T) +
        Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  rcases stepDiffAt_mds env alg T invSqrtPullWeight measurable_invSqrtPullWeight
    invSqrtPullWeight_mem_Icc with ⟨hx_meas, hx_zero, hx_bdd, _⟩
  have haz := azuma_hoeffding_mds (μ := trajMeasure env alg T) zero_le_one hδ hδ1 hx_meas
    hx_zero hx_bdd
  rw [one_mul] at haz; refine haz.trans (measureReal_mono fun ω hω ↦ ?_)
  have hsum_eq : (∑ t ∈ Finset.range T, stepDiffAt alg T invSqrtPullWeight t ω) =
      expectedInvSqrtPullSum alg T ω - ∑ t : Fin T,
        (1 : ℝ) / Real.sqrt (max (pullCountHist (ω t).1 (prefixHist t.1 t.2.le ω)) 1 : ℕ) := by
    rw [expectedInvSqrtPullSum_def,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ stepDiffAt alg T invSqrtPullWeight t ω),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp [stepDiffAt, t.2, stepCenteredDiff_prefixHist, stepPolicyMean, invSqrtPullWeight]
  have hdet := sum_inv_sqrt_pullCount_le T ω
  change expectedInvSqrtPullSum alg T ω ≤ _
  linarith [show ∑ t ∈ Finset.range T, stepDiffAt alg T invSqrtPullWeight t ω ≤
    Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) from hω]
end AzumaPullSum
/-! ### High-probability KL-UCB regret upper bounds (Section 4.2 & Appendix A.2) -/
section RegretUpperBounds
variable {A : Type*} [Fintype A]
private lemma one_le_T_mul_card [Nonempty A] {T : ℕ} (hT : 1 ≤ T) :
    (1 : ℝ) ≤ (T : ℝ) * Fintype.card A := by
  nlinarith [Nat.one_le_cast (α := ℝ).mpr hT,
    Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := A))]
variable [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
private lemma cumulativeRegret_klUcbAlg_le_on_asymmetric [Nonempty A] {env : BanditEnv A}
    (hbdd : env.IsBounded) {η : ℝ} (hη : 0 < η) (πref : PMF A) {T : ℕ} (hT : 1 ≤ T)
    {δ δ_u : ℝ} (hδ_u : 0 < δ_u) (hle : δ_u ≤ δ)
    (hlog : 0 ≤ Real.log ((T : ℝ) * Fintype.card A / δ_u)) {ω : Hist A T}
    (hlow : ω ∈ lowerOptimisticEvent env T δ) (hup : ω ∈ upperEmpiricalEvent env T δ_u) :
    cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        8 * η * Real.log ((T : ℝ) * Fintype.card A / δ_u) *
          expectedInvPullSum (klUcbAlg η πref T δ) T ω ∧
      cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        2 * Real.sqrt (2 * Real.log ((T : ℝ) * Fintype.card A / δ_u)) *
          expectedInvSqrtPullSum (klUcbAlg η πref T δ) T ω := by
  let L : ℝ := Real.log ((T : ℝ) * Fintype.card A / δ_u)
  constructor
  · rw [cumulativeRegret_def, expectedInvPullSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    let h := prefixHist t.1 t.2.le ω
    have how : ∀ a : A, env.mean a ≤ klUcbOptimisticReward T δ h a ∧
        klUcbOptimisticReward T δ h a - env.mean a ≤ 2 * ucbBonusHist T δ_u a h :=
      optimistic_and_width_on_asymmetric_events hbdd hT hδ_u hle hlow hup t.2.le
    have hstep := klUcbAlg_policy η πref T δ t.1 h ▸
      subOptGap_gibbsPolicy_le_of_optimistic hη πref fun a ↦ (how a).1
    have hterm : ∀ a : A, (klUcbOptimisticReward T δ h a - env.mean a) ^ 2 ≤
        8 * L * ((1 : ℝ) / (max (pullCountHist a h) 1 : ℕ)) := fun a ↦ by
      refine (pow_le_pow_left₀ (sub_nonneg.mpr (how a).1) (how a).2 2).trans_eq ?_
      rw [ucbBonusHist_def, mul_pow,
        Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog) (Nat.cast_nonneg _))]
      dsimp [L]; ring
    refine hstep.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hterm a) ENNReal.toReal_nonneg)
      hη.le).trans_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [cumulativeRegret_def, expectedInvSqrtPullSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    let h := prefixHist t.1 t.2.le ω
    have how : ∀ a : A, env.mean a ≤ klUcbOptimisticReward T δ h a ∧
        klUcbOptimisticReward T δ h a - env.mean a ≤ 2 * ucbBonusHist T δ_u a h :=
      optimistic_and_width_on_asymmetric_events hbdd hT hδ_u hle hlow hup t.2.le
    have hstep := klUcbAlg_policy η πref T δ t.1 h ▸
      subOptGap_gibbsPolicy_le_expected_diff_of_optimistic hη πref fun a ↦ (how a).1
    have hterm : ∀ a : A, klUcbOptimisticReward T δ h a - env.mean a ≤
        2 * Real.sqrt (2 * L) * ((1 : ℝ) / Real.sqrt (max (pullCountHist a h) 1 : ℕ)) := fun a ↦ by
      refine (how a).2.trans_eq ?_
      rw [ucbBonusHist_def]; change 2 * Real.sqrt (2 * L / (max (pullCountHist a h) 1 : ℕ)) = _
      rw [Real.sqrt_div (mul_nonneg zero_le_two hlog)]; ring
    refine hstep.trans ((Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hterm a) ENNReal.toReal_nonneg).trans_eq ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma measureReal_klUcbAlg_asymmetric (env : BanditEnv A) (hbdd : env.IsBounded)
    (πref : PMF A) {T : ℕ} (hT : 1 ≤ T) {η δ c B : ℝ} (hδ : 0 < δ)
    (f : Hist A T → ℝ) (hf : Measurable f)
    (hc : [Nonempty A] → 0 ≤ Real.log (2 * (T : ℝ) * Fintype.card A / δ) → 0 ≤ c)
    (hreg : [Nonempty A] → 0 ≤ Real.log ((T : ℝ) * Fintype.card A / (δ / 2)) →
      ∀ ω, ω ∈ lowerOptimisticEvent env T δ → ω ∈ upperEmpiricalEvent env T (δ / 2) →
        cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤ c * f ω)
    (hconc : [Nonempty A] → δ < 1 / 2 → 1 - δ / 2 ≤
      (trajMeasure env (klUcbAlg η πref T δ) T).real {ω | f ω ≤ B}) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤ c * B} := by
  let ⟨a₀, _⟩ := πref.support_nonempty
  have : Nonempty A := ⟨a₀⟩
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ (0 : ℝ)).trans measureReal_nonneg
  have hδ_lt : δ < 1 / 2 := lt_of_not_ge hδ_half
  let alg := klUcbAlg η πref T δ
  have hdiv_eq : (T : ℝ) * Fintype.card A / (δ / 2) = 2 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  have hlog2 : 0 ≤ Real.log (2 * (T : ℝ) * Fintype.card A / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith [one_le_T_mul_card (A := A) hT]))
  have hlog : 0 ≤ Real.log ((T : ℝ) * Fintype.card A / (δ / 2)) := hdiv_eq ▸ hlog2
  have hm_lu := (measurableSet_lower_and_upperEmpiricalEvent env T δ).1.inter
    (measurableSet_lower_and_upperEmpiricalEvent env T (δ / 2)).2
  have hprob_lu := measureReal_of_inter_subset (trajMeasure env alg T)
    (measurableSet_lower_and_upperEmpiricalEvent env T δ).1
    (measurableSet_lower_and_upperEmpiricalEvent env T (δ / 2)).2 Set.Subset.rfl
    (measureReal_lowerOptimisticEvent_ge_one_sub_delta env hbdd alg hT hδ hδ_lt)
    (measureReal_upperEmpiricalEvent_ge_one_sub_delta env hbdd alg hT (half_pos hδ))
  refine (by linarith : 1 - 2 * δ ≤ 1 - ((δ + δ / 2) + δ / 2)).trans
    (measureReal_of_inter_subset (trajMeasure env alg T) hm_lu
      (measurableSet_le hf measurable_const)
      (fun ω ⟨⟨hlow, hup⟩, hfB⟩ ↦
        (hreg hlog ω hlow hup).trans (mul_le_mul_of_nonneg_left hfB (hc hlog2)))
      hprob_lu (hconc hδ_lt))

/-- **Theorem 4.2 (`\label{thm:upperbound}`, high-regularization / fast rate)**: for every
$[0, 1]$-bounded $1$-sub-Gaussian bandit environment `env`, reference policy `πref`, horizon
$T \ge 1$, $\eta > 0$, and $\delta > 0$, with probability at least $1 - 2\delta$ the cumulative
regret of Algorithm 1 (`klUcbAlg η πref T δ`) is $\tilde{O}(\eta |A| \log^2(T + 1))$. -/
theorem thm_upperbound_fast (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A) {T : ℕ}
    (hT : 1 ≤ T) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        8 * η * Real.log (2 * (T : ℝ) * Fintype.card A / δ) *
          (8 * (Fintype.card A : ℝ) * Real.log ((T : ℝ) + 1) +
            6 * Real.log (2 * (max (Nat.clog 2 T) 1 : ℝ) / δ))} := by
  have hdiv : (T : ℝ) * Fintype.card A / (δ / 2) = 2 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  exact measureReal_klUcbAlg_asymmetric env hbdd πref hT hδ
    (expectedInvPullSum _ T) (measurable_expectedInvPullSum _ T) (fun hlog ↦ by positivity)
    (fun hlog ω hlow hup ↦ hdiv ▸ (cumulativeRegret_klUcbAlg_le_on_asymmetric hbdd hη πref hT
      (half_pos hδ) (by linarith) hlog hlow hup).1)
    (fun _ ↦ by
      have hp := measureReal_sum_expected_inv_pullCount_le_succ env
        (klUcbAlg η πref T δ) hT (half_pos hδ)
      rwa [show (max (Nat.clog 2 T) 1 : ℝ) / (δ / 2) = 2 * (max (Nat.clog 2 T) 1 : ℝ) / δ by
        field_simp [hδ.ne']] at hp)

/-- Sharp $T \ge 2$ specialization of `thm_upperbound_fast` for `klUcbAlg η πref T δ` written
directly in terms of $\log T$ and $\lceil \log_2 T \rceil$ (`\label{eq:0005}`, $1 - 2\delta$). -/
theorem thm_upperbound_fast_logT (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A) {T : ℕ}
    (hT : 2 ≤ T) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        8 * η * Real.log (2 * (T : ℝ) * Fintype.card A / δ) *
          (8 * (Fintype.card A : ℝ) * Real.log T +
            6 * Real.log (2 * (Nat.clog 2 T : ℝ) / δ))} := by
  have hdiv : (T : ℝ) * Fintype.card A / (δ / 2) = 2 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  exact measureReal_klUcbAlg_asymmetric env hbdd πref (by omega) hδ
    (expectedInvPullSum _ T) (measurable_expectedInvPullSum _ T) (fun hlog ↦ by positivity)
    (fun hlog ω hlow hup ↦ hdiv ▸ (cumulativeRegret_klUcbAlg_le_on_asymmetric hbdd hη πref
      (by omega) (half_pos hδ) (by linarith) hlog hlow hup).1)
    (fun _ ↦ by
      have hp := measureReal_sum_expected_inv_pullCount_le env (klUcbAlg η πref T δ) hT
        (half_pos hδ)
      rwa [show (Nat.clog 2 T : ℝ) / (δ / 2) = 2 * (Nat.clog 2 T : ℝ) / δ by
        field_simp [hδ.ne']] at hp)

/-- **Theorem 4.2 (`\label{thm:upperbound}`, low-regularization / slow rate)**: for every
$[0, 1]$-bounded $1$-sub-Gaussian bandit environment `env`, reference policy `πref`, horizon
$T \ge 1$, $\eta > 0$, and $\delta > 0$, with probability at least $1 - 2\delta$ the cumulative
regret of Algorithm 1 (`klUcbAlg η πref T δ`) is $\tilde{O}(\sqrt{|A| T \log T})$. -/
theorem thm_upperbound_slow (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A) {T : ℕ}
    (hT : 1 ≤ T) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        2 * Real.sqrt (2 * Real.log (2 * (T : ℝ) * Fintype.card A / δ)) *
          ((Fintype.card A : ℝ) + 2 * Real.sqrt ((Fintype.card A : ℝ) * T) +
            Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)))} := by
  have hdiv : (T : ℝ) * Fintype.card A / (δ / 2) = 2 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  exact measureReal_klUcbAlg_asymmetric env hbdd πref hT hδ
    (expectedInvSqrtPullSum _ T) (measurable_expectedInvSqrtPullSum _ T) (fun _ ↦ by positivity)
    (fun hlog ω hlow hup ↦ hdiv ▸ (cumulativeRegret_klUcbAlg_le_on_asymmetric hbdd hη πref hT
      (half_pos hδ) (by linarith) hlog hlow hup).2)
    (fun hδ_lt ↦ by
      have hp := measureReal_sum_expected_inv_sqrt_pullCount_le env (klUcbAlg η πref T δ) T
        (half_pos hδ) (by linarith)
      rwa [show 1 / (δ / 2) = 2 / δ by field_simp [hδ.ne']] at hp)

/-- **Theorem 4.2 (`\label{thm:upperbound}`, simultaneous two-regime bound)**: for every
$[0, 1]$-bounded $1$-sub-Gaussian bandit environment `env`, reference policy `πref`, horizon
$T \ge 1$, $\eta > 0$, and $\delta > 0$, with probability at least $1 - 2\delta$ Algorithm 1
(`klUcbAlg η πref T δ`) simultaneously satisfies both the $\tilde{O}(\eta |A| \log^2(T + 1))$ fast
rate and the $\tilde{O}(\sqrt{|A| T \log T})$ slow rate. -/
theorem thm_upperbound (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A) {T : ℕ}
    (hT : 1 ≤ T) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤ min
        (8 * η * Real.log (4 * (T : ℝ) * Fintype.card A / δ) *
          (8 * (Fintype.card A : ℝ) * Real.log ((T : ℝ) + 1) +
            6 * Real.log (4 * (max (Nat.clog 2 T) 1 : ℝ) / δ)))
        (2 * Real.sqrt (2 * Real.log (4 * (T : ℝ) * Fintype.card A / δ)) *
          ((Fintype.card A : ℝ) + 2 * Real.sqrt ((Fintype.card A : ℝ) * T) +
            Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))))} := by
  let ⟨a₀, _⟩ := πref.support_nonempty
  have : Nonempty A := ⟨a₀⟩
  let alg := klUcbAlg η πref T δ
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ (0 : ℝ)).trans measureReal_nonneg
  have hδ_lt : δ < 1 / 2 := lt_of_not_ge hδ_half
  have hδ4 : 0 < δ / 4 := by positivity
  have hdiv4 : (T : ℝ) * Fintype.card A / (δ / 4) = 4 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  have hlog4 : 0 ≤ Real.log ((T : ℝ) * Fintype.card A / (δ / 4)) := hdiv4 ▸ Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by linarith [one_le_T_mul_card (A := A) hT]))
  have hE_low := measureReal_lowerOptimisticEvent_ge_one_sub_delta env hbdd alg hT hδ hδ_lt
  have hE_up := measureReal_upperEmpiricalEvent_ge_one_sub_delta env hbdd alg hT hδ4
  have hE_peel := measureReal_sum_expected_inv_pullCount_le_succ env alg hT hδ4
  rw [show (max (Nat.clog 2 T) 1 : ℝ) / (δ / 4) = 4 * (max (Nat.clog 2 T) 1 : ℝ) / δ by
    field_simp [hδ.ne']] at hE_peel
  have hE_az := measureReal_sum_expected_inv_sqrt_pullCount_le env alg T (half_pos hδ) (by linarith)
  rw [show 1 / (δ / 2) = 2 / δ by field_simp [hδ.ne']] at hE_az
  have hm_low := (measurableSet_lower_and_upperEmpiricalEvent env T δ).1
  have hm_up := (measurableSet_lower_and_upperEmpiricalEvent env T (δ / 4)).2
  have hm_peel : MeasurableSet {ω | expectedInvPullSum alg T ω ≤
      8 * (Fintype.card A : ℝ) * Real.log ((T : ℝ) + 1) +
        6 * Real.log (4 * (max (Nat.clog 2 T) 1 : ℝ) / δ)} :=
    measurableSet_le (measurable_expectedInvPullSum alg T) measurable_const
  have hm_az : MeasurableSet {ω | expectedInvSqrtPullSum alg T ω ≤
      (Fintype.card A : ℝ) + 2 * Real.sqrt ((Fintype.card A : ℝ) * T) +
        Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))} :=
    measurableSet_le (measurable_expectedInvSqrtPullSum alg T) measurable_const
  have h12 := measureReal_of_inter_subset (trajMeasure env alg T) hm_low hm_up
    Set.Subset.rfl hE_low hE_up
  have h123 := measureReal_of_inter_subset (trajMeasure env alg T) (hm_low.inter hm_up) hm_peel
    Set.Subset.rfl h12 hE_peel
  refine (by linarith : 1 - 2 * δ ≤ 1 - (((δ + δ / 4) + δ / 4) + δ / 2)).trans
    (measureReal_of_inter_subset (trajMeasure env alg T) ((hm_low.inter hm_up).inter hm_peel) hm_az
      (fun ω ⟨⟨⟨hlow, hup⟩, hpeel⟩, haz⟩ ↦ by
        have hdet := cumulativeRegret_klUcbAlg_le_on_asymmetric hbdd hη πref hT hδ4
          (by linarith) hlog4 hlow hup
        exact le_min (α := ℝ) ((hdiv4 ▸ hdet.1).trans
            (mul_le_mul_of_nonneg_left hpeel (by rw [← hdiv4]; positivity)))
          ((hdiv4 ▸ hdet.2).trans (mul_le_mul_of_nonneg_left haz (by positivity))))
      h123 hE_az)

/-- High-regularization transition-scale bound ($0 < \eta \le \sqrt{T / |A|}$, $1 - 2\delta$) for
unmodified Algorithm 1 (`klUcbAlg η πref T δ`). -/
theorem thm_upperbound_high_reg (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A) {T : ℕ}
    (hT : 1 ≤ T) {η δ : ℝ} (hη : 0 < η) (hη_hi : η ≤ Real.sqrt ((T : ℝ) / Fintype.card A))
    (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T δ) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T δ) T ω ≤
        8 * Real.sqrt ((T : ℝ) / Fintype.card A) *
          Real.log (2 * (T : ℝ) * Fintype.card A / δ) *
          (8 * (Fintype.card A : ℝ) * Real.log ((T : ℝ) + 1) +
            6 * Real.log (2 * (max (Nat.clog 2 T) 1 : ℝ) / δ))} := by
  let ⟨a₀, _⟩ := πref.support_nonempty
  have : Nonempty A := ⟨a₀⟩
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ (0 : ℝ)).trans measureReal_nonneg
  have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ) * Fintype.card A / δ) := Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by linarith [one_le_T_mul_card (A := A) hT]))
  have hlogT_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hC1 : (1 : ℝ) ≤ max (Nat.clog 2 T : ℝ) 1 := le_max_right _ _
  have hclog_nn : 0 ≤ Real.log (2 * (max (Nat.clog 2 T) 1 : ℝ) / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  refine (thm_upperbound_fast env hbdd πref hT hη hδ).trans (measureReal_mono fun ω hω ↦ ?_)
  change cumulativeRegret env.mean η πref _ T ω ≤ _ at hω ⊢
  exact hω.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hlog_nn)
    (by positivity))

/-- Calibrated fast-rate bound for `klUcbAlg η πref T (δ / 2)` ($T \ge 2$, $1 - 2\delta$). -/
theorem thm_upperbound_fast_calibrated (env : BanditEnv A) (hbdd : env.IsBounded) (πref : PMF A)
    {T : ℕ} (hT : 2 ≤ T) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env (klUcbAlg η πref T (δ / 2)) T).real
      {ω | cumulativeRegret env.mean η πref (klUcbAlg η πref T (δ / 2)) T ω ≤
        8 * η * Real.log (2 * (T : ℝ) * Fintype.card A / δ) *
          (8 * (Fintype.card A : ℝ) * Real.log T + 6 * Real.log ((Nat.clog 2 T : ℝ) / δ))} := by
  let ⟨a₀, _⟩ := πref.support_nonempty
  have : Nonempty A := ⟨a₀⟩
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact (by linarith : 1 - 2 * δ ≤ (0 : ℝ)).trans measureReal_nonneg
  let alg := klUcbAlg η πref T (δ / 2)
  have hdiv : (T : ℝ) * Fintype.card A / (δ / 2) = 2 * (T : ℝ) * Fintype.card A / δ := by
    field_simp [hδ.ne']
  have hlog : 0 ≤ Real.log ((T : ℝ) * Fintype.card A / (δ / 2)) := hdiv ▸ Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by linarith [one_le_T_mul_card (A := A) (by omega : 1 ≤ T)]))
  refine (by linarith : 1 - 2 * δ ≤ 1 - (δ + δ)).trans (measureReal_of_inter_subset
    (trajMeasure env alg T) (measurableSet_optimisticEvent env T (δ / 2))
    (measurableSet_le (measurable_expectedInvPullSum alg T) measurable_const)
    (fun ω ⟨hω1, hω2⟩ ↦ by
      rw [mem_optimisticEvent_iff] at hω1
      have hlow : ω ∈ lowerOptimisticEvent env T (δ / 2) := (mem_lowerOptimisticEvent_iff ..).mpr
        fun t ht a ↦ by linarith [(abs_le.mp (hω1 t ht a)).1]
      have hup : ω ∈ upperEmpiricalEvent env T (δ / 2) := (mem_upperEmpiricalEvent_iff ..).mpr
        fun t ht a ↦ (abs_le.mp (hω1 t ht a)).2
      have h1 := (cumulativeRegret_klUcbAlg_le_on_asymmetric hbdd hη πref (by omega)
        (half_pos hδ) le_rfl hlog hlow hup).1
      change cumulativeRegret env.mean η πref alg T ω ≤ _
      exact (hdiv ▸ h1).trans (mul_le_mul_of_nonneg_left hω2 (by rw [← hdiv]; positivity)))
    (measureReal_optimisticEvent_half_ge_one_sub_delta env hbdd alg (T := T) (by omega) hδ)
    (measureReal_sum_expected_inv_pullCount_le env alg hT hδ))
end RegretUpperBounds

/-! ### Joint non-vacuity on a 9-arm Gaussian bandit -/

/-- Concrete intended-domain instantiation of Theorem 4.2 on a 9-arm $[0, 1]$-bounded Gaussian
bandit with distinct arm means $r(i) = i / 8$, uniform reference policy, $T = 100$, $\eta = 2$,
and $\delta = 1 / 20$, achieving confidence at least $9 / 10 > 0$. -/
theorem nonvacuous_thm_upperbound_fin9 :
    let r : Fin 9 → ℝ := fun i ↦ (i.1 : ℝ) / 8
    let env := gaussianBanditEnv r
    let πref := PMF.uniformFintype (Fin 9)
    (9 / 10 : ℝ) ≤ (trajMeasure env (klUcbAlg 2 πref 100 (1 / 20)) 100).real
      {ω | cumulativeRegret env.mean 2 πref (klUcbAlg 2 πref 100 (1 / 20)) 100 ω ≤ min
        (8 * 2 * Real.log (4 * (100 : ℝ) * Fintype.card (Fin 9) / (1 / 20)) *
          (8 * (Fintype.card (Fin 9) : ℝ) * Real.log ((100 : ℝ) + 1) +
            6 * Real.log (4 * (max (Nat.clog 2 100) 1 : ℝ) / (1 / 20))))
        (2 * Real.sqrt (2 * Real.log (4 * (100 : ℝ) * Fintype.card (Fin 9) / (1 / 20))) *
          ((Fintype.card (Fin 9) : ℝ) + 2 * Real.sqrt ((Fintype.card (Fin 9) : ℝ) * 100) +
            Real.sqrt (2 * (100 : ℝ) * Real.log (2 / (1 / 20)))))} := by
  have hbdd : (gaussianBanditEnv (fun i : Fin 9 ↦ (i.1 : ℝ) / 8)).IsBounded :=
    (gaussianBanditEnv _).isBounded_def.mpr fun i ↦ by
      simp only [gaussianBanditEnv_mean, Set.mem_Icc]
      exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2)
        (by norm_num)⟩
  have h := thm_upperbound (gaussianBanditEnv (fun i : Fin 9 ↦ (i.1 : ℝ) / 8)) hbdd
    (PMF.uniformFintype (Fin 9)) (T := 100) (by omega) (η := 2) (δ := 1 / 20)
    (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2603_02155
