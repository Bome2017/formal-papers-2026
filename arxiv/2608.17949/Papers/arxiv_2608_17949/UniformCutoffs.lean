module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.GuessworkBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform Entropy Cutoffs, Permutation Invariance, and Asymptotic Log-Rate Sandwiches

Uniform finite-blocklength type-cutoff lemmas, permutation invariance of conditional types and type
classes, and asymptotic log-rate sandwich lemmas supporting Proposition 1, Theorem 1, and Theorem 2
of Girish–Motter–Telatar (`arXiv:2608.17949v1`, Section 3). All results depend only on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter InformationTheory

namespace Papers.arxiv_2608_17949

/-! ### 1. Entropy Continuity Bounds and Polynomial-Exponential Growth -/

section ContinuityAndGrowth

private lemma exists_delta_pmfEntropy2_le {α : Type*} [Fintype α] {B : ℝ} (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : PMF α) (x₀ : α), 1 - (P x₀).toReal ≤ δ → pmfEntropy2 P ≤ B := by
  classical
  have hcont : ∀ a : ℝ, ContinuousAt (fun u : ℝ ↦ Real.negMulLog u / Real.log 2) a := fun _ ↦
    (Real.continuous_negMulLog.continuousAt).div_const _
  let c : ℝ := B / (2 * ((Fintype.card α : ℝ) + 1))
  have hc : 0 < c := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hcont 0) c hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont 1) c hc
  refine ⟨min δ₀ δ₁ / 2, by positivity, fun P x₀ hle ↦ ?_⟩
  have hPx₀_le1 : (P x₀).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P x₀)
  have hdist1 : dist (P x₀).toReal 1 < δ₁ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hPx₀_le1)]
    exact hle.trans_lt (by linarith [min_le_right δ₀ δ₁])
  have hterm_eq : ∀ u : ℝ, Real.negMulLog u / Real.log 2 = -u * Real.logb 2 u := fun u ↦ by
    rw [Real.logb, Real.negMulLog]; ring
  have hterm_x₀ : -(P x₀).toReal * Real.logb 2 (P x₀).toReal < c := by
    have h := hδ₁ hdist1
    rw [hterm_eq, hterm_eq, Real.logb_one, mul_zero, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hterm_ne : ∀ x : α, x ≠ x₀ → -(P x).toReal * Real.logb 2 (P x).toReal < c := fun x hx ↦ by
    have h1 := P.sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h1
    have h2 := Finset.single_le_sum (f := fun y : α ↦ (P y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    have hdist0 : dist (P x).toReal 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      linarith [min_le_left δ₀ δ₁]
    have h := hδ₀ hdist0
    rw [hterm_eq, hterm_eq, neg_zero, zero_mul, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [pmfEntropy2_def, ← Finset.sum_neg_distrib]
  simp_rw [← neg_mul]
  refine (Finset.sum_le_sum (g := fun _ : α ↦ c) fun x _ ↦ ?_).trans ?_
  · by_cases hx : x = x₀
    · subst hx; exact hterm_x₀.le
    · exact (hterm_ne x hx).le
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) + 1 := by positivity
    calc
      (Fintype.card α : ℝ) * c ≤ ((Fintype.card α : ℝ) + 1) * c :=
        mul_le_mul_of_nonneg_right (by linarith) hc.le
      _ = B / 2 := by dsimp [c]; field_simp [hcard_pos.ne']
      _ ≤ B := by linarith

private lemma exists_delta_abs_pmfEntropy2_sub_le {α : Type*} [Fintype α] {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : PMF α,
      (∀ a : α, |(P a).toReal - (Q a).toReal| ≤ δ) → |pmfEntropy2 P - pmfEntropy2 Q| ≤ η := by
  have hunif : UniformContinuousOn (fun u : ℝ ↦ Real.negMulLog u / Real.log 2) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_negMulLog.div_const _).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (η / ((Fintype.card α : ℝ) + 1)) (by positivity)
  refine ⟨δ / 2, by positivity, fun P Q happrox ↦ ?_⟩
  have hmem : ∀ R : PMF α, ∀ a : α, (R a).toReal ∈ Set.Icc (0 : ℝ) 1 := fun R a ↦
    ⟨ENNReal.toReal_nonneg, by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one R a)⟩
  rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two,
    pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  simp_rw [sub_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ : α ↦ η / ((Fintype.card α : ℝ) + 1))
      fun a _ ↦ ?_).trans ?_)
  · have hdist : dist (P a).toReal (Q a).toReal < δ := by
      rw [Real.dist_eq]; exact (happrox a).trans_lt (by linarith)
    exact (hδ (P a).toReal (hmem P a) (Q a).toReal (hmem Q a) hdist).le
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) + 1 := by positivity
    calc
      (Fintype.card α : ℝ) * (η / ((Fintype.card α : ℝ) + 1))
        ≤ ((Fintype.card α : ℝ) + 1) * (η / ((Fintype.card α : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η := by field_simp [hcard_pos.ne']

/-- For any polynomial degree `d : ℕ` and positive growth rate `γ > 0`, eventually
$(n + 2)^d < 2^{(n + 1) \gamma}$. -/
theorem exists_nat_poly_lt_rpow {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((n + 2 : ℝ) ^ d) < (2 : ℝ) ^ ((n + 1 : ℝ) * γ) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℝ) ^ d) / (2 : ℝ) ^ ((n + 1 : ℝ) * γ)) atTop (nhds 0) := by
    let r : ℝ := (2 : ℝ) ^ (-γ)
    have hr0 : 0 < r := Real.rpow_pos_of_pos zero_lt_two (-γ)
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
    have hpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by rwa [abs_of_pos hr0])
    have hbound : ∀ n : ℕ,
        ((n + 2 : ℝ) ^ d) / (2 : ℝ) ^ ((n + 1 : ℝ) * γ) ≤
          ((2 : ℝ) ^ d * r) * ((n + 1 : ℝ) ^ d * r ^ n) := fun n ↦ by
      have hpow_le : (n + 2 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (n + 1 : ℝ) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
      have hdiv_eq : (1 : ℝ) / (2 : ℝ) ^ ((n + 1 : ℝ) * γ) = r * r ^ n := by
        dsimp [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) n, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, one_div, ← Real.rpow_neg zero_le_two]
        congr 1; ring
      rw [div_eq_mul_inv, ← one_div, hdiv_eq]
      calc (n + 2 : ℝ) ^ d * (r * r ^ n)
          ≤ ((2 : ℝ) ^ d * (n + 1 : ℝ) ^ d) * (r * r ^ n) :=
            mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hr0.le (pow_nonneg hr0.le n))
        _ = ((2 : ℝ) ^ d * r) * ((n + 1 : ℝ) ^ d * r ^ n) := by ring
    have hshift : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ d * r ^ n) atTop (nhds 0) := by
      have h2 : (fun n : ℕ ↦ (n + 1 : ℝ) ^ d * r ^ n) =
          fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) / r := by
        ext n
        rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']
      rw [h2, ← zero_div r]
      exact (hpow_lim.comp (tendsto_add_atTop_nat 1)).div_const r
    refine squeeze_zero (fun n ↦ div_nonneg (pow_nonneg (by positivity) d)
      (Real.rpow_pos_of_pos zero_lt_two _).le) hbound ?_
    simpa using tendsto_const_nhds.mul hshift
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨N, fun n hn ↦
    (div_lt_one (Real.rpow_pos_of_pos zero_lt_two ((n + 1 : ℝ) * γ))).mp (hN n hn)⟩

end ContinuityAndGrowth

/-! ### 2. Uniform Lower-Tail Conditional and Unconditional Entropy Cutoffs -/

section UniformLowerCutoffs

private lemma condEntropy2_eq_zero_of_support_empty {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    {W : β → PMF α} {xMax : β → α}
    (hS : Finset.univ.filter (fun p : β × α ↦ W p.1 p.2 ≠ 0 ∧ p.2 ≠ xMax p.1) = ∅)
    {y : Fin n → β} {x : Fin n → α}
    (hsupp : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    condEntropy2 (empiricalJointType x y) = 0 := by
  rw [← jointOfCondPMF_empiricalType_condEmpiricalType x y, condEntropy2_jointOfCondPMF]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : empiricalType y b = 0
  · simp [hb]
  · have hpure : condEmpiricalType x y b = PMF.pure (xMax b) := by
      have hother : ∀ a' : α, a' ≠ xMax b → condEmpiricalType x y b a' = 0 := fun a' ha' ↦ by
        have hW0 : W b a' = 0 := by
          by_contra hne
          have hmem : (b, a') ∈
              Finset.univ.filter (fun p : β × α ↦ W p.1 p.2 ≠ 0 ∧ p.2 ≠ xMax p.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a'), hne, ha'⟩
          rw [hS] at hmem; exact Finset.notMem_empty _ hmem
        exact hsupp b hb a' hW0
      have hsum1 : ∑ a' : α, (condEmpiricalType x y b a').toReal = 1 :=
        (condEmpiricalType x y b).sum_toReal_eq_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (xMax b)),
        Finset.sum_eq_zero fun a' ha' ↦ by simp [hother a' (Finset.mem_erase.mp ha').1],
        add_zero] at hsum1
      have hxMax1 : condEmpiricalType x y b (xMax b) = 1 :=
        (ENNReal.toReal_eq_one_iff _).mp hsum1
      ext a
      by_cases ha : a = xMax b
      · subst ha; simp [hxMax1]
      · simp [ha, hother a ha]
    rw [hpure, pmfEntropy2_pure, mul_zero]

private lemma condEmpiricalType_pure_mix_entropy {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (Q_y : PMF β) (V R : β → PMF α) (xMax : β → α) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : ∀ b a, (R b a).toReal = (1 - t) * (V b a).toReal + t * (PMF.pure (xMax b) a).toReal) :
    (1 - t) * condEntropy2 (jointOfCondPMF Q_y V) ≤ condEntropy2 (jointOfCondPMF Q_y R) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [condEntropy2_jointOfCondPMF, condEntropy2_jointOfCondPMF, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← mul_assoc, mul_comm (1 - t) (Q_y b).toReal, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hconc : (1 - t) * pmfEntropy2 (V b) + t * pmfEntropy2 (PMF.pure (xMax b)) ≤
      pmfEntropy2 (R b) := by
    simp_rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def,
      ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle := Real.concaveOn_negMulLog.2
      (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (V b a).toReal))
      (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (PMF.pure (xMax b) a).toReal))
      h1t ht0 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul, ← hR b a] using hle
  simpa [pmfEntropy2_pure] using hconc

private lemma condCrossEntropy2_sub_pure_mix_ge {α β : Type*} [Fintype α] [Fintype β]
    {W V R : β → PMF α} {Q_y : PMF β} {xMax : β → α}
    (hsupp : CondSuppLe V W Q_y) (hWxMax : ∀ b, W b (xMax b) ≠ 0)
    {t c₀ : ℝ} (ht0 : 0 ≤ t)
    (hc₀ : ∀ b a, W b a ≠ 0 → a ≠ xMax b →
      c₀ ≤ Real.logb 2 ((W b (xMax b)).toReal / (W b a).toReal))
    (hR : ∀ b a, (R b a).toReal = (1 - t) * (V b a).toReal + t * (PMF.pure (xMax b) a).toReal) :
    t * c₀ * ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal) ≤
      condCrossEntropy2 V W Q_y - condCrossEntropy2 R W Q_y := by
  classical
  rw [condCrossEntropy2_sub_condCrossEntropy2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hyb : Q_y b = 0
  · simp [hyb]
  · have hWx_pos : 0 < (W b (xMax b)).toReal :=
      ENNReal.toReal_pos (hWxMax b) ((W b).apply_ne_top (xMax b))
    have hdiff : ∀ a : α,
        (V b a).toReal - (R b a).toReal = t * ((V b a).toReal - (PMF.pure (xMax b) a).toReal) :=
      fun a ↦ by rw [hR b a]; ring
    simp_rw [hdiff, mul_assoc, ← Finset.mul_sum]
    rw [show t * (c₀ * ((Q_y b).toReal * (1 - (V b (xMax b)).toReal))) =
        (Q_y b).toReal * (t * ((1 - (V b (xMax b)).toReal) * c₀)) by ring]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ ht0) ENNReal.toReal_nonneg
    have hsub :
        ∑ a : α, (PMF.pure (xMax b) a).toReal * Real.logb 2 (1 / (W b a).toReal) =
          ∑ a : α, (V b a).toReal * Real.logb 2 (1 / (W b (xMax b)).toReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (xMax b)),
        Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1],
        add_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        ← Finset.sum_mul, (V b).sum_toReal_eq_one, one_mul]
    have hsum_V :
        ∑ a : α, ((V b a).toReal - (PMF.pure (xMax b) a).toReal) *
            Real.logb 2 (1 / (W b a).toReal) =
          ∑ a : α, (V b a).toReal *
            (Real.logb 2 (1 / (W b a).toReal) - Real.logb 2 (1 / (W b (xMax b)).toReal)) := by
      calc ∑ a : α, ((V b a).toReal - (PMF.pure (xMax b) a).toReal) *
              Real.logb 2 (1 / (W b a).toReal)
          = ∑ a : α, (V b a).toReal * Real.logb 2 (1 / (W b a).toReal) -
              ∑ a : α, (PMF.pure (xMax b) a).toReal * Real.logb 2 (1 / (W b a).toReal) := by
            simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
        _ = ∑ a : α, (V b a).toReal * Real.logb 2 (1 / (W b a).toReal) -
              ∑ a : α, (V b a).toReal * Real.logb 2 (1 / (W b (xMax b)).toReal) := by
            rw [hsub]
        _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hsum_c₀ :
        (1 - (V b (xMax b)).toReal) * c₀ =
          ∑ a : α, if a = xMax b then (0 : ℝ) else (V b a).toReal * c₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (xMax b)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add,
        Finset.sum_congr rfl fun a ha ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp ha).1,
        ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ (xMax b)),
        (V b).sum_toReal_eq_one]
    rw [hsum_V, hsum_c₀]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : a = xMax b
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      by_cases hVa : V b a = 0
      · simp [hVa]
      · have hWa : W b a ≠ 0 := fun h ↦ hVa (hsupp b hyb a h)
        have hWa_pos : 0 < (W b a).toReal := ENNReal.toReal_pos hWa ((W b).apply_ne_top a)
        have hlog_eq : Real.logb 2 (1 / (W b a).toReal) - Real.logb 2 (1 / (W b (xMax b)).toReal) =
            Real.logb 2 ((W b (xMax b)).toReal / (W b a).toReal) := by
          rw [one_div, one_div, Real.logb_inv, Real.logb_inv,
            Real.logb_div hWx_pos.ne' hWa_pos.ne']; ring
        rw [hlog_eq]
        exact mul_le_mul_of_nonneg_left (hc₀ b a hWa ha) ENNReal.toReal_nonneg

/-- **Uniform lower-tail conditional entropy cutoff lemma**: under fiberwise unique maximizers
of `W : β → PMF α`, for every `h > 0` and `ε > 0`, there exists `N₀ : ℕ` (uniform over all
optimal conditional rankings `G`, observations `y : Fin (n + 1) → β`, and `x : Fin (n + 1) → α`)
such that whenever `n ≥ N₀`, `CondSuppLe (condEmpiricalType x y) W (empiricalType y)`, and
`(G x y : ℝ) < (2 : ℝ) ^ ((n + 1 : ℝ) * h)`, we have
`condEntropy2 (empiricalJointType x y) ≤ h + ε`. -/
theorem exists_nat_condEntropy2_le_of_condGuesswork_lt {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    (W : β → PMF α) (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ),
        IsOptimalCondGuesswork (n + 1) W G →
        ∀ (y : Fin (n + 1) → β) (x : Fin (n + 1) → α),
          CondSuppLe (condEmpiricalType x y) W (empiricalType y) →
          (G x y : ℝ) < (2 : ℝ) ^ ((n + 1 : ℝ) * h) →
          condEntropy2 (empiricalJointType x y) ≤ h + ε := by
  classical
  let xMax : β → α := fun y ↦ (huniq y).choose
  have hxMax : ∀ y : β, ∀ x ≠ xMax y, W y x < W y (xMax y) := fun y ↦ (huniq y).choose_spec
  have hWxMax_ne : ∀ y : β, W y (xMax y) ≠ 0 := fun y ↦ by
    obtain ⟨x₁, hx₁⟩ := (W y).support_nonempty
    by_cases h1 : x₁ = xMax y
    · rwa [← h1]
    · exact ne_of_gt ((pos_iff_ne_zero.mpr ((W y).mem_support_iff x₁ |>.mp hx₁)).trans
        (hxMax y x₁ h1))
  let S : Finset (β × α) :=
    Finset.univ.filter (fun p : β × α ↦ W p.1 p.2 ≠ 0 ∧ p.2 ≠ xMax p.1)
  by_cases hS : S = ∅
  · exact ⟨0, fun n _ _ _ y x hsupp _ ↦ by
      rw [condEntropy2_eq_zero_of_support_empty hS hsupp]; linarith⟩
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have ⟨p₀, hp₀⟩ := hS_ne
    let c₀ : ℝ := S.inf' hS_ne
      (fun p : β × α ↦ Real.logb 2 ((W p.1 (xMax p.1)).toReal / (W p.1 p.2).toReal))
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨p_min, hp_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hS_ne
        (fun p : β × α ↦ Real.logb 2 ((W p.1 (xMax p.1)).toReal / (W p.1 p.2).toReal))
      change c₀ = _ at hmin_eq
      rw [hmin_eq]
      have hlt : (W p_min.1 p_min.2).toReal < (W p_min.1 (xMax p_min.1)).toReal :=
        (ENNReal.toReal_lt_toReal ((W p_min.1).apply_ne_top p_min.2)
          ((W p_min.1).apply_ne_top (xMax p_min.1))).mpr
          (hxMax p_min.1 p_min.2 (Finset.mem_filter.mp hp_min).2.2)
      have hWp_pos : 0 < (W p_min.1 p_min.2).toReal :=
        ENNReal.toReal_pos (Finset.mem_filter.mp hp_min).2.1 ((W p_min.1).apply_ne_top p_min.2)
      exact Real.logb_pos one_lt_two ((one_lt_div hWp_pos).mpr hlt)
    have hlog_card_pos : 0 < Real.logb 2 (Fintype.card α) :=
      Real.logb_pos one_lt_two (by exact_mod_cast
        Fintype.one_lt_card_iff.mpr ⟨p₀.2, xMax p₀.1, (Finset.mem_filter.mp hp₀).2.2⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_pmfEntropy2_le (α := α) (B :=
      (h + ε) / 2) (by positivity)
    let η₀ : ℝ := δ * (h + ε) / (2 * Real.logb 2 (Fintype.card α))
    have hη₀_pos : 0 < η₀ := by positivity
    let t : ℝ := ε / (2 * (h + ε))
    have ht_pos : 0 < t := by positivity
    have ht_lt_one : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    let γ : ℝ := t * c₀ * η₀
    have hγ_pos : 0 < γ := by positivity
    let C_W : ℝ := (Fintype.card α : ℝ) *
      ∑ b : β, ∑ a : α, |Real.logb 2 (1 / (W b a).toReal)|
    obtain ⟨δ_ent, hδ_ent_pos, hδ_ent⟩ :=
      exists_delta_abs_pmfEntropy2_sub_le (α := α) (η := ε / 8) (by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β)
      (γ := ε / 4) (by positivity)
    let C_ent : ℝ :=
      (Fintype.card β : ℝ) * (Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent
    let N₂ : ℕ := Nat.ceil (C_W / γ) + 1
    let N₃ : ℕ := Nat.ceil (8 * C_ent / ε) + 1
    refine ⟨max N₁ (max N₂ N₃), fun n hn G hG y x hsupp hG_lt ↦ ?_⟩
    by_contra! hgt
    let Q_y : PMF β := empiricalType (n := n + 1) y
    let V : β → PMF α := condEmpiricalType (n := n + 1) x y
    have hgt' : h + ε < condEntropy2 (jointOfCondPMF Q_y V) := by
      simpa only [Q_y, V, jointOfCondPMF_empiricalType_condEmpiricalType] using hgt
    have hsum_def_gt : η₀ ≤ ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal) := by
      have hsplit : condEntropy2 (jointOfCondPMF Q_y V) ≤ (h + ε) / 2 +
          (Real.logb 2 (Fintype.card α) / δ) *
            ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal) := by
        rw [condEntropy2_jointOfCondPMF, Finset.mul_sum,
          show (h + ε) / 2 = ∑ b : β, (Q_y b).toReal * ((h + ε) / 2) by
            rw [← Finset.sum_mul, Q_y.sum_toReal_eq_one, one_mul],
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hdef_nn : 0 ≤ 1 - (V b (xMax b)).toReal := sub_nonneg.mpr <| by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (V b) (xMax b))
        by_cases hdef : 1 - (V b (xMax b)).toReal ≤ δ
        · have h1 := mul_le_mul_of_nonneg_left (hδ (V b) (xMax b) hdef)
            (ENNReal.toReal_nonneg (a := Q_y b))
          have h2 : 0 ≤ (Real.logb 2 (Fintype.card α) / δ) *
              ((Q_y b).toReal * (1 - (V b (xMax b)).toReal)) := by positivity
          linarith
        · push Not at hdef
          have h1 := mul_le_mul_of_nonneg_left (pmfEntropy2_le_logb_card (V b))
            (ENNReal.toReal_nonneg (a := Q_y b))
          have h2 := mul_le_mul_of_nonneg_left ((one_le_div hδ_pos).mpr hdef.le)
            (mul_nonneg (ENNReal.toReal_nonneg (a := Q_y b)) hlog_card_pos.le)
          have h3 : 0 ≤ (Q_y b).toReal * ((h + ε) / 2) := by positivity
          linarith [show (Q_y b).toReal * Real.logb 2 (Fintype.card α) *
              ((1 - (V b (xMax b)).toReal) / δ) = (Real.logb 2 (Fintype.card α) / δ) *
                ((Q_y b).toReal * (1 - (V b (xMax b)).toReal)) by ring]
      have hscaled := mul_le_mul_of_nonneg_left (show (h + ε) / 2 ≤
          (Real.logb 2 (Fintype.card α) / δ) *
            ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal) by linarith)
        (div_nonneg hδ_pos.le hlog_card_pos.le)
      have hleft : (δ / Real.logb 2 (Fintype.card α)) * ((h + ε) / 2) = η₀ := by
        dsimp [η₀]; ring
      have hright : (δ / Real.logb 2 (Fintype.card α)) * ((Real.logb 2 (Fintype.card α) / δ) *
          ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal)) =
          ∑ b : β, (Q_y b).toReal * (1 - (V b (xMax b)).toReal) := by
        field_simp [hδ_pos.ne', hlog_card_pos.ne']
      linarith
    have hR_nn : ∀ b a, 0 ≤ (1 - t) * (V b a).toReal + t * (PMF.pure (xMax b) a).toReal :=
      fun b a ↦ add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        (mul_nonneg ht_pos.le ENNReal.toReal_nonneg)
    let R : β → PMF α := fun b ↦
      PMF.ofFintype (fun a ↦ ENNReal.ofReal ((1 - t) * (V b a).toReal +
        t * (PMF.pure (xMax b) a).toReal)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hR_nn b a]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, (V b).sum_toReal_eq_one,
            (PMF.pure (xMax b)).sum_toReal_eq_one]; simp)
    have hR_apply : ∀ b a, (R b a).toReal =
        (1 - t) * (V b a).toReal + t * (PMF.pure (xMax b) a).toReal :=
      fun b a ↦ ENNReal.toReal_ofReal (hR_nn b a)
    have hR_ent : h + ε / 2 < condEntropy2 (jointOfCondPMF Q_y R) := by
      have hconc := condEmpiricalType_pure_mix_entropy Q_y V R xMax ht_pos.le ht_lt_one.le hR_apply
      have hid_t : (1 - t) * (h + ε) = h + ε / 2 := by
        have hne : h + ε ≠ 0 := by positivity
        dsimp [t]; field_simp; ring
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
      nlinarith
    have hR_supp : CondSuppLe R W Q_y := fun b hyb a hWba ↦ by
      have hne : a ≠ xMax b := fun h ↦ hWxMax_ne b (h ▸ hWba)
      have hVa : V b a = 0 := hsupp b hyb a hWba
      simp [R, hVa, hne]
    have hR_cross : γ ≤ condCrossEntropy2 V W Q_y - condCrossEntropy2 R W Q_y :=
      (mul_le_mul_of_nonneg_left hsum_def_gt (mul_nonneg ht_pos.le hc₀_pos.le)).trans
        (condCrossEntropy2_sub_pure_mix_ge hsupp hWxMax_ne ht_pos.le (fun b a hWba ha ↦
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hWba, ha⟩)) hR_apply)
    obtain ⟨V', hV'_mem, hV'R, hV'_approx⟩ := exists_condType_approx (n := n + 1) y R
    have hV'W : CondSuppLe V' W Q_y := fun b hyb a hWba ↦ hV'R b hyb a (hR_supp b hyb a hWba)
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hV'_lt : condGuessTypeLt W Q_y V' V := by
      rw [condGuessTypeLt_iff]
      have hceil : C_W / γ ≤ (n : ℝ) := Nat.le_of_ceil_le
        (by have : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
            dsimp [N₂] at this; omega)
      have hCW_lt : C_W / (n + 1 : ℝ) < γ := by
        rw [div_lt_iff₀ hn_pos]
        linarith [(div_lt_iff₀ hγ_pos).mp (lt_of_le_of_lt hceil (lt_add_one _))]
      have habs := abs_condCrossEntropy2_sub_le (n := n + 1) y V' R W hV'_approx
      change |condCrossEntropy2 V' W Q_y - condCrossEntropy2 R W Q_y| ≤
          C_W / ((n + 1 : ℕ) : ℝ) at habs
      rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring] at habs
      linarith [(le_abs_self _).trans habs]
    have hEnt_diff :
        |condEntropy2 (jointOfCondPMF Q_y V') - condEntropy2 (jointOfCondPMF Q_y R)| ≤ ε / 4 := by
      rw [condEntropy2_jointOfCondPMF, condEntropy2_jointOfCondPMF, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ b : β,
          |(Q_y b).toReal * pmfEntropy2 (V' b) - (Q_y b).toReal * pmfEntropy2 (R b)| ≤
            (Q_y b).toReal * (ε / 8) +
              ((Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent) /
                (n + 1 : ℝ) := fun b ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases hcnt : (Fintype.card α : ℝ) / δ_ent < (empiricalCount y b : ℝ)
        · have hcnt_pos : 0 < empiricalCount y b := by
            exact_mod_cast lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hδ_ent_pos.le) hcnt
          have h1 : (Q_y b).toReal * |pmfEntropy2 (V' b) - pmfEntropy2 (R b)| ≤
              (Q_y b).toReal * (ε / 8) :=
            mul_le_mul_of_nonneg_left (hδ_ent (V' b) (R b) fun a ↦
              (hV'_approx b hcnt_pos a).trans ((div_le_iff₀ (Nat.cast_pos.mpr hcnt_pos)).mpr
                (by linarith [(div_le_iff₀ hδ_ent_pos).mp hcnt.le]))) ENNReal.toReal_nonneg
          have h2 : 0 ≤ ((Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent) /
              (n + 1 : ℝ) := by positivity
          linarith
        · push Not at hcnt
          have hQb_le : (Q_y b).toReal ≤ ((Fintype.card α : ℝ) / δ_ent) / (n + 1 : ℝ) := by
            have hq : (Q_y b).toReal = (empiricalCount y b : ℝ) / (n + 1 : ℝ) := by
              change (empiricalType (n := n + 1) y b).toReal = _
              rw [toReal_empiricalType_apply, Nat.cast_add, Nat.cast_one]
            rw [hq]; exact div_le_div_of_nonneg_right hcnt hn_pos.le
          have hent_le : |pmfEntropy2 (V' b) - pmfEntropy2 (R b)| ≤ Real.logb 2 (Fintype.card α) :=
            abs_sub_le_iff.mpr
              ⟨by linarith [pmfEntropy2_le_logb_card (V' b), pmfEntropy2_nonneg (R b)],
               by linarith [pmfEntropy2_le_logb_card (R b), pmfEntropy2_nonneg (V' b)]⟩
          have h1 := mul_le_mul hQb_le hent_le (abs_nonneg _) (by positivity)
          have h2 : 0 ≤ (Q_y b).toReal * (ε / 8) := by positivity
          linarith [show ((Fintype.card α : ℝ) / δ_ent) / (n + 1 : ℝ) *
              Real.logb 2 (Fintype.card α) =
            ((Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent) / (n + 1 : ℝ) by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun b _ ↦ hterm_le b).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Q_y.sum_toReal_eq_one, one_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hceil : 8 * C_ent / ε ≤ (n : ℝ) := Nat.le_of_ceil_le
        (by have : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
            dsimp [N₃] at this; omega)
      have hC_ent_le : (Fintype.card β : ℝ) *
          (((Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent) / (n + 1 : ℝ)) ≤
          ε / 8 := by
        rw [show (Fintype.card β : ℝ) *
            (((Fintype.card α : ℝ) * Real.logb 2 (Fintype.card α) / δ_ent) / (n + 1 : ℝ)) =
            C_ent / (n + 1 : ℝ) by dsimp [C_ent]; ring, div_le_iff₀ hn_pos]
        nlinarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt hceil (lt_add_one _))]
      linarith
    have hV'_ent : h + ε / 4 < condEntropy2 (jointOfCondPMF Q_y V') := by
      linarith [neg_le_of_abs_le hEnt_diff]
    have hpoly := hN₁ n (le_trans (le_max_left _ _) hn)
    have hden_pos : 0 < ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) := by positivity
    have hrpow_lt : (2 : ℝ) ^ ((n + 1 : ℝ) * h) < (2 : ℝ) ^ ((n + 1 : ℝ) * (h + ε / 4)) /
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) := by
      rw [lt_div_iff₀ hden_pos]
      refine (mul_lt_mul_of_pos_left hpoly (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq ?_
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hrpow_le : (2 : ℝ) ^ ((n + 1 : ℝ) * (h + ε / 4)) /
          ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * condEntropy2 (jointOfCondPMF Q_y V')) /
          ((((n + 1 : ℕ) : ℝ) + 1) ^ (Fintype.card α * Fintype.card β)) := by
      rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
        show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hV'_ent.le hn_pos.le)) hden_pos.le
    have hcard_ge := card_condTypeClass_ge_div_rpow_condEntropy2 hV'_mem
    have hcard_le : ((condTypeClass V' y).card : ℝ) ≤ (condGuessworkTypeLower W V y : ℝ) := by
      exact_mod_cast card_condTypeClass_le_condGuessworkTypeLower hV'_mem hV'W hV'_lt
    have hG_gt : (condGuessworkTypeLower W V y : ℝ) < (G x y : ℝ) := by
      exact_mod_cast condGuessworkTypeLower_lt_of_isOptimalCondGuesswork hG hsupp
    linarith

private lemma condEmpiricalType_unit_apply {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (x : Fin n → α) (y : Fin n → Unit) :
    condEmpiricalType x y () = empiricalType x := by
  have hy_unit : empiricalType y = PMF.pure () := by
    have h1 : ((empiricalType y) ()).toReal = 1 := by
      simpa only [Fintype.sum_unique] using (empiricalType y).sum_toReal_eq_one
    ext u; cases u
    simpa only [PMF.pure_apply_self] using (ENNReal.toReal_eq_one_iff _).mp h1
  have hy_ne : (empiricalJointType x y).map Prod.snd () ≠ 0 := by
    rw [map_snd_empiricalJointType, hy_unit, PMF.pure_apply_self]; exact one_ne_zero
  ext a
  rw [condEmpiricalType_def, condXGivenYPMF_apply_of_ne_zero hy_ne, map_snd_empiricalJointType,
    hy_unit, PMF.pure_apply_self, div_one, empiricalJointType_apply, empiricalType_apply]
  congr 2; simp [empiricalCount_def]

/-- **Uniform lower-tail unconditional entropy cutoff lemma**: under a unique maximizer of
`P : PMF α`, for every `h > 0` and `ε > 0`, there exists `N₀ : ℕ` (uniform over all optimal
rankings `G` and all sequences `x : Fin (n + 1) → α`) such that whenever `n ≥ N₀`,
`SuppLe (empiricalType x) P`, and `(G x : ℝ) < (2 : ℝ) ^ ((n + 1 : ℝ) * h)`, we have
`pmfEntropy2 (empiricalType x) ≤ h + ε`. -/
theorem exists_nat_pmfEntropy2_le_of_uncondGuesswork_lt {α : Type*}
    [Fintype α] [DecidableEq α] (P : PMF α)
    (huniq : ∃ x₀, ∀ x ≠ x₀, P x < P x₀) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (G : (Fin (n + 1) → α) → ℕ),
        IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) G →
        ∀ (x : Fin (n + 1) → α),
          SuppLe (empiricalType x) P →
          (G x : ℝ) < (2 : ℝ) ^ ((n + 1 : ℝ) * h) →
          pmfEntropy2 (empiricalType x) ≤ h + ε := by
  have ⟨x₀, _⟩ := huniq
  have : Nonempty α := ⟨x₀⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_condEntropy2_le_of_condGuesswork_lt (α := α) (β := Unit)
    (fun _ ↦ P) (fun _ ↦ huniq) hh hε
  refine ⟨N₀, fun n hn G hG x hsupp hG_lt ↦ ?_⟩
  let y : Fin (n + 1) → Unit := fun _ ↦ ()
  have hcond_supp : CondSuppLe (condEmpiricalType x y) (fun _ ↦ P) (empiricalType y) :=
    fun u _ a hPa ↦ by cases u; rw [condEmpiricalType_unit_apply]; exact hsupp a hPa
  have hres := hN₀ n hn (fun x' _ ↦ G x') (isOptimalCondGuesswork_iff.mpr fun _ ↦ hG)
    y x hcond_supp hG_lt
  have hent_eq : condEntropy2 (empiricalJointType x y) = pmfEntropy2 (empiricalType x) := by
    rw [← jointOfCondPMF_empiricalType_condEmpiricalType x y, condEntropy2_jointOfCondPMF,
      Fintype.sum_unique, condEmpiricalType_unit_apply,
      show ((empiricalType y) ()).toReal = 1 by
        simpa only [Fintype.sum_unique] using (empiricalType y).sum_toReal_eq_one,
      one_mul]
  rwa [hent_eq] at hres

end UniformLowerCutoffs

/-! ### 3. Uniform Upper-Tail Entropy Cutoffs -/

section UniformUpperCutoffs

private lemma sub_lt_of_rpow_lt_poly_mul {n d : ℕ} {h ε S : ℝ}
    (hpoly : ((n + 2 : ℝ) ^ d) < (2 : ℝ) ^ ((n + 1 : ℝ) * ε))
    (hgt : (2 : ℝ) ^ ((n + 1 : ℝ) * h) <
      ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ ((n + 1 : ℝ) * S)) : h - ε < S := by
  have hrpow_lt : (2 : ℝ) ^ ((n + 1 : ℝ) * h) < (2 : ℝ) ^ ((n + 1 : ℝ) * (ε + S)) := by
    calc (2 : ℝ) ^ ((n + 1 : ℝ) * h)
        < ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ ((n + 1 : ℝ) * S) := hgt
      _ < (2 : ℝ) ^ ((n + 1 : ℝ) * ε) * (2 : ℝ) ^ ((n + 1 : ℝ) * S) :=
        mul_lt_mul_of_pos_right hpoly (Real.rpow_pos_of_pos zero_lt_two _)
      _ = (2 : ℝ) ^ ((n + 1 : ℝ) * (ε + S)) := by rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hexp_lt : (n + 1 : ℝ) * h < (n + 1 : ℝ) * (ε + S) := by
    by_contra! hle
    exact not_le_of_gt hrpow_lt (Real.rpow_le_rpow_of_exponent_le one_le_two hle)
  linarith [lt_of_mul_lt_mul_left hexp_lt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]

/-- **Uniform upper-tail unconditional entropy cutoff lemma**: for any `P : PMF α`, `h : ℝ`,
and `ε > 0`, there exists `N₀ : ℕ` (uniform over all optimal rankings `G` and all sequences
`x : Fin (n + 1) → α`) such that whenever `n ≥ N₀`, `SuppLe (empiricalType x) P`, and
`(2 : ℝ) ^ ((n + 1 : ℝ) * h) < (G x : ℝ)`, we have
`h - ε ≤ sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' (empiricalType x)})`.
-/
theorem exists_nat_le_sSup_pmfEntropy2_of_uncondGuesswork_gt {α : Type*}
    [Fintype α] [DecidableEq α] (P : PMF α) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (G : (Fin (n + 1) → α) → ℕ),
        IsOptimalGuesswork (PMF.pi (fun _ : Fin (n + 1) ↦ P)) G →
        ∀ (x : Fin (n + 1) → α),
          SuppLe (empiricalType x) P →
          (2 : ℝ) ^ ((n + 1 : ℝ) * h) < (G x : ℝ) →
          h - ε ≤ sSup (pmfEntropy2 '' {Q' : PMF α |
            SuppLe Q' P ∧ guessTypeLe P Q' (empiricalType x)}) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α) (γ := ε) hε
  refine ⟨N₀, fun n hn G hG x hsupp hG_gt ↦ ?_⟩
  set S : ℝ := sSup (pmfEntropy2 '' {Q' : PMF α |
    SuppLe Q' P ∧ guessTypeLe P Q' (empiricalType x)})
  have h1 : (G x : ℝ) ≤ (guessworkTypeUpper (n + 1) P (empiricalType x) : ℝ) := by
    exact_mod_cast le_guessworkTypeUpper_of_isOptimalGuesswork hG hsupp
  have h2 := guessworkTypeUpper_le_mul_rpow_sSup (n := n + 1) P (empiricalType x)
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring] at h2
  exact (sub_lt_of_rpow_lt_poly_mul (hN₀ n hn) (hG_gt.trans_le (h1.trans h2))).le

/-- **Uniform upper-tail conditional entropy cutoff lemma**: for any `W : β → PMF α`, `h : ℝ`,
and `ε > 0`, there exists `N₀ : ℕ` (uniform over all optimal conditional rankings `G`,
observations `y : Fin (n + 1) → β`, and `x : Fin (n + 1) → α`) such that whenever
`n ≥ N₀`, `CondSuppLe (condEmpiricalType x y) W (empiricalType y)`, and
`(2 : ℝ) ^ ((n + 1 : ℝ) * h) < (G x y : ℝ)`, we have
`h - ε ≤ sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) '' ...)`. -/
theorem exists_nat_le_sSup_condEntropy2_of_condGuesswork_gt {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    (W : β → PMF α) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ),
        IsOptimalCondGuesswork (n + 1) W G →
        ∀ (y : Fin (n + 1) → β) (x : Fin (n + 1) → α),
          CondSuppLe (condEmpiricalType x y) W (empiricalType y) →
          (2 : ℝ) ^ ((n + 1 : ℝ) * h) < (G x y : ℝ) →
          h - ε ≤
            sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
              {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
                condGuessTypeLe W (empiricalType y) V' (condEmpiricalType x y)}) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β) (γ := ε) hε
  refine ⟨N₀, fun n hn G hG y x hsupp hG_gt ↦ ?_⟩
  set S : ℝ :=
    sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
      {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
        condGuessTypeLe W (empiricalType y) V' (condEmpiricalType x y)})
  have h1 : (G x y : ℝ) ≤ (condGuessworkTypeUpper W (condEmpiricalType x y) y : ℝ) := by
    exact_mod_cast le_condGuessworkTypeUpper_of_isOptimalCondGuesswork hG hsupp
  have h2 := condGuessworkTypeUpper_le_mul_rpow_sSup (n := n + 1) W (condEmpiricalType x y) y
  rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring,
    show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring] at h2
  exact (sub_lt_of_rpow_lt_poly_mul (hN₀ n hn) (hG_gt.trans_le (h1.trans h2))).le

end UniformUpperCutoffs

/-! ### 4. Permutation Invariance of Conditional Types and Type Classes -/

section PermutationInvariance

/-- Two sequences `y, y₀ : Fin n → β` have the same empirical type iff one is obtained from the
other by a coordinate permutation `Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_empiricalType_eq {n : ℕ} [NeZero n] {β : Type*}
    [Fintype β] [DecidableEq β] {y y₀ : Fin n → β} (hy : empiricalType y = empiricalType y₀) :
    ∃ σ : Equiv.Perm (Fin n), y ∘ σ = y₀ := by
  have hcnt : ∀ b : β, Fintype.card {i : Fin n // y₀ i = b} =
      Fintype.card {i : Fin n // y i = b} := fun b ↦ by
    simp only [Fintype.card_subtype]
    simpa only [empiricalCount_def] using ((empiricalType_eq_iff y y₀).mp hy b).symm
  let g : ∀ b : β, {i : Fin n // y₀ i = b} ≃ {i : Fin n // y i = b} :=
    fun b ↦ Fintype.equivOfCardEq (hcnt b)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y₀).symm.trans
      ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨σ, funext fun i ↦ (g (y₀ i) ⟨i, rfl⟩).2⟩

private lemma empiricalJointType_comp_perm {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (x : Fin n → α) (y : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    empiricalJointType (x ∘ σ) (y ∘ σ) = empiricalJointType x y := by
  rw [empiricalJointType_def, empiricalJointType_def, empiricalType_eq_iff]
  intro p
  rw [empiricalCount_def, empiricalCount_def]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ⟨σ.symm j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp_apply] using (Finset.mem_filter.mp hj).2⟩,
      σ.apply_symm_apply j⟩)

/-- If `empiricalType y = empiricalType y₀`, then the sets of conditional $n$-types `nCondTypes y`
and `nCondTypes y₀` coincide. -/
theorem nCondTypes_eq_of_empiricalType_eq {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    {y y₀ : Fin n → β} (hy : empiricalType y = empiricalType y₀) :
    nCondTypes (α := α) y = nCondTypes (α := α) y₀ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq hy
  have hσ_symm : y₀ ∘ σ.symm = y := by
    ext i; simpa [Function.comp_apply] using (congrFun hσ (σ.symm i)).symm
  ext V
  simp only [mem_nCondTypes_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ σ, ?_⟩, fun ⟨x', hx'⟩ ↦ ⟨x' ∘ σ.symm, ?_⟩⟩
  · have hjoint : empiricalJointType (x ∘ σ) y₀ = empiricalJointType x y := by
      have h := empiricalJointType_comp_perm x y σ; rwa [hσ] at h
    simpa only [condEmpiricalType_def, hjoint] using hx
  · have hjoint : empiricalJointType (x' ∘ σ.symm) y = empiricalJointType x' y₀ := by
      have h := empiricalJointType_comp_perm x' y₀ σ.symm; rwa [hσ_symm] at h
    simpa only [condEmpiricalType_def, hjoint] using hx'

/-- If `empiricalType y = empiricalType y₀`, then `condTypeClass V y` and `condTypeClass V y₀`
have equal cardinalities. -/
theorem card_condTypeClass_eq_of_empiricalType_eq {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (V : β → PMF α)
    {y y₀ : Fin n → β} (hy : empiricalType y = empiricalType y₀) :
    (condTypeClass V y).card = (condTypeClass V y₀).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq hy
  refine Finset.card_bij (fun x _ ↦ x ∘ σ)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i))
    (fun x' hx' ↦ ⟨x' ∘ σ.symm, ?_, by ext i; simp⟩)
  · rw [mem_condTypeClass_iff] at hx ⊢
    rw [← hσ, empiricalJointType_comp_perm, hσ, ← hy]; exact hx
  · rw [mem_condTypeClass_iff] at hx' ⊢
    have hcomp : (x' ∘ σ.symm) ∘ σ = x' := by ext i; simp
    have hjoint : empiricalJointType (x' ∘ σ.symm) y = empiricalJointType x' y₀ := by
      have h := empiricalJointType_comp_perm (x' ∘ σ.symm) y σ
      rw [hcomp, hσ] at h; exact h.symm
    rw [hjoint, hy]; exact hx'

end PermutationInvariance

/-! ### 5. Asymptotic Log-Rate Sandwich Helpers -/

section LogRateSandwich

/-- Convergence from eventual membership in `Set.Icc (L - ε) (L + ε)` for every `ε > 0`. -/
theorem tendsto_of_eventually_Icc {ι : Type*} {l : Filter ι} {u : ι → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ x in l, u x ∈ Set.Icc (L - ε) (L + ε)) : Tendsto u l (nhds L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with x hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Nonnegativity of `-Real.logb 2 p / k` when `0 < p ≤ 1` and `0 ≤ k`. -/
theorem neg_div_logb_nonneg_of_pos_of_le_one {p k : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hk : 0 ≤ k) :
    0 ≤ -Real.logb 2 p / k :=
  div_nonneg (neg_nonneg.mpr (Real.logb_nonpos one_lt_two hp0.le hp1)) hk

/-- Eventual strict positivity of `p n` from an eventual polynomial-exponential lower bound
$2^{-(n + 1) c} / (n + 2)^d \le p(n)$. -/
theorem eventually_pos_of_div_rpow_le {p : ℕ → ℝ} {c : ℝ} {d : ℕ}
    (hbound : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * c) / ((n + 2 : ℝ) ^ d) ≤ p n) :
    ∀ᶠ n : ℕ in atTop, 0 < p n := by
  filter_upwards [hbound] with n hn
  exact (by positivity : 0 < (2 : ℝ) ^ (-(n + 1 : ℝ) * c) / ((n + 2 : ℝ) ^ d)).trans_le hn

/-- Eventual asymptotic lower bound $c - \varepsilon \le -\frac{1}{n + 1} \log_2 p(n)$ from an
eventual polynomial-exponential upper bound $p(n) \le (n + 2)^d 2^{-(n + 1) c}$. -/
theorem eventually_le_neg_div_logb_of_le_mul_rpow {p : ℕ → ℝ} {c : ℝ} {d : ℕ}
    (hp : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hbound : ∀ᶠ n : ℕ in atTop, p n ≤ ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c - ε ≤ -Real.logb 2 (p n) / (n + 1 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_poly_lt_rpow (d := d) (γ := ε) hε
  filter_upwards [hp, hbound, eventually_ge_atTop N] with n hp_n hn_le hnN
  have hlt : p n < (2 : ℝ) ^ ((n + 1 : ℝ) * (ε - c)) := by
    calc p n ≤ ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c) := hn_le
      _ < (2 : ℝ) ^ ((n + 1 : ℝ) * ε) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c) :=
        mul_lt_mul_of_pos_right (hN n hnN) (Real.rpow_pos_of_pos zero_lt_two _)
      _ = (2 : ℝ) ^ ((n + 1 : ℝ) * (ε - c)) := by rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hlog : Real.logb 2 (p n) < (n + 1 : ℝ) * (ε - c) :=
    (Real.logb_lt_logb one_lt_two hp_n hlt).trans_eq (Real.logb_rpow zero_lt_two one_lt_two.ne')
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))]; nlinarith

/-- Eventual asymptotic upper bound $-\frac{1}{n + 1} \log_2 p(n) \le c + \varepsilon$ from an
eventual polynomial-exponential lower bound $2^{-(n + 1) c} / (n + 2)^d \le p(n)$. -/
theorem eventually_neg_div_logb_le_of_div_rpow_le {p : ℕ → ℝ} {c : ℝ} {d : ℕ}
    (hbound : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * c) / ((n + 2 : ℝ) ^ d) ≤ p n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -Real.logb 2 (p n) / (n + 1 : ℝ) ≤ c + ε := by
  obtain ⟨N, hN⟩ := exists_nat_poly_lt_rpow (d := d) (γ := ε) hε
  filter_upwards [hbound, eventually_ge_atTop N] with n hn_le hnN
  have hpow_pos : 0 < (2 : ℝ) ^ (-(n + 1 : ℝ) * (c + ε)) := Real.rpow_pos_of_pos zero_lt_two _
  have hlt : (2 : ℝ) ^ (-(n + 1 : ℝ) * (c + ε)) < p n := by
    have hdiv_lt := div_lt_div_of_pos_left (Real.rpow_pos_of_pos zero_lt_two (-(n + 1 : ℝ) * c))
      (by positivity : 0 < (n + 2 : ℝ) ^ d) (hN n hnN)
    have heq : (2 : ℝ) ^ (-(n + 1 : ℝ) * (c + ε)) =
        (2 : ℝ) ^ (-(n + 1 : ℝ) * c) / (2 : ℝ) ^ ((n + 1 : ℝ) * ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    linarith [heq]
  have hlog : -(n + 1 : ℝ) * (c + ε) < Real.logb 2 (p n) := by
    simpa only [Real.logb_rpow zero_lt_two one_lt_two.ne'] using
      Real.logb_lt_logb one_lt_two hpow_pos hlt
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))]; nlinarith

end LogRateSandwich

end Papers.arxiv_2608_17949

end
