module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_00296.RankOneOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Impossibility of Zero-Shot Super-Resolution Without Output Regularity

This module formalizes the minimax lower bound, combined impossibility theorem, statement-errata
counterexamples, and intended-domain non-vacuity witness from Section 4 and Appendix A.3 of Unique
Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in Operator Learning?"*
(`arXiv:2606.00296v1`):

1. **Minimax lower bound and combined impossibility theorem** (Section 4, Appendix A.3):
   extended-nonnegative and Bochner expected test-error lower bounds
   `Papers.arxiv_2606_00296.impossibility_part_two_lintegral` and
   `Papers.arxiv_2606_00296.impossibility_part_two`, and the combined impossibility theorem
   `Papers.arxiv_2606_00296.impossibility_of_zeroShot_superResolution`.
2. **Counterexamples for statement discrepancies in the source theorem**:
   `Papers.arxiv_2606_00296.impossibility_abs_counterexample` (showing that replacing
   `a ≤ v x ≤ 1` by `a ≤ |v x| ≤ 1` admits a sign-changing unit-modulus input `v₀` with
   `weightedMoment v₀ = 0`, making every operator in `rankOneOperatorClass` vanish on `v₀`) and
   `Papers.arxiv_2606_00296.impossibility_fixed_G_counterexample` (showing that quantifying
   `∃ G ∈ rankOneOperatorClass` before `∀ Fhat` fails because the constant estimator
   `fun _ v y ↦ G.toFun v y` achieves `0` test error).
3. **Intended-domain non-vacuity witness**:
   `Papers.arxiv_2606_00296.impossibility_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2606_00296.impossibility_part_two_lintegral`,
  `Papers.arxiv_2606_00296.impossibility_part_two`,
  `Papers.arxiv_2606_00296.impossibility_of_zeroShot_superResolution`
* `Papers.arxiv_2606_00296.impossibility_abs_counterexample`,
  `Papers.arxiv_2606_00296.impossibility_fixed_G_counterexample`
* `Papers.arxiv_2606_00296.impossibility_nonvacuity_witness`

## Source correspondence

* Section 4 and Appendix A.3 (`\label{thm:lb-general}`, part (ii)):
  `impossibility_part_two_lintegral`, `impossibility_part_two`,
  `impossibility_of_zeroShot_superResolution`.

## Formalization Notes

Two formalization notes apply to the informal statement of Theorem 1
in `arXiv:2606.00296v1`:

1. **Positivity vs. absolute value bound on inputs**: Section 4 states `a ≤ |v(x)| ≤ 1`, whereas
   Appendix A uses `v(x) ≥ a` (`a ≤ v(x) ≤ 1`). With `a ≤ |v(x)| ≤ 1`, the input
   `v₀(x) = 1` on `[0, 1 / √2)` and `-1` on `[1 / √2, 1)` satisfies `|v₀(x)| = 1` everywhere
   yet `∫₀¹ x v₀(x) dx = 0`, so every `G ∈ rankOneOperatorClass` vanishes on `v₀`
   (`Papers.arxiv_2606_00296.impossibility_abs_counterexample`).
2. **Quantifier order and training-sample expectation**: Section 4 places `∃ G ∈ \mathcal{G}`
   before `∀ \widehat{F}_n` and omits the outer expectation over `(v₁, ..., vₙ)`. With `∃ G`
   before `∀ \widehat{F}_n`, the constant estimator `fun _ v y ↦ G.toFun v y` achieves `0` test
   error (`Papers.arxiv_2606_00296.impossibility_fixed_G_counterexample`). Appendix A.3 instead
   averages over Rademacher signs to produce `G ∈ \mathcal{G}` depending on `\widehat{F}_n` for
   the sample-averaged test error.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators Papers.arxiv_2606_00296

/-! ### 1. Minimax Lower Bound and Combined Impossibility Theorem -/

private noncomputable def embedGridSign (N₂ : ℕ) (hN₂ : 0 < N₂)
    (η : unitIntervalGrid N₂ hN₂ → Bool) (q : QUnit) : Bool := by
  classical
  exact if hq : q.1 ∈ unitIntervalGrid N₂ hN₂ then η ⟨q.1, hq⟩ else false

private lemma rademacherKernelFun_embedGridSign {N₂ : ℕ} (hN₂ : 0 < N₂)
    (η : unitIntervalGrid N₂ hN₂ → Bool) {y : ℝ} (hy : y ∈ unitIntervalGrid N₂ hN₂) :
    rademacherKernelFun (embedGridSign N₂ hN₂ η) y = if η ⟨y, hy⟩ then 1 else -1 := by
  have hyQ : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ) :=
    ⟨unitIntervalGrid_subset_Ico N₂ hN₂ hy, unitIntervalGrid_subset_rat N₂ hN₂ hy⟩
  have h1 : embedGridSign N₂ hN₂ η ⟨y, hyQ⟩ = η ⟨y, hy⟩ := by
    rw [embedGridSign]
    apply dite_eq_left
  rw [rademacherKernelFun_of_mem _ hyQ, h1]

private noncomputable def flipGridSign {N₂ : ℕ} {hN₂ : 0 < N₂}
    (p₀ : unitIntervalGrid N₂ hN₂) (η : unitIntervalGrid N₂ hN₂ → Bool) :
    unitIntervalGrid N₂ hN₂ → Bool := by
  classical
  exact Function.update η p₀ (!(η p₀))

private lemma flipGridSign_involutive {N₂ : ℕ} {hN₂ : 0 < N₂}
    (p₀ : unitIntervalGrid N₂ hN₂) :
    Function.Involutive (flipGridSign p₀) := by
  classical
  intro η
  ext p
  dsimp [flipGridSign]
  by_cases hp : p = p₀
  · subst hp
    simp
  · simp [hp]

private lemma rademacherKernelFun_embedGridSign_flip_self {N₂ : ℕ} (hN₂ : 0 < N₂)
    (η : unitIntervalGrid N₂ hN₂ → Bool) {y₀ : ℝ} (hy₀ : y₀ ∈ unitIntervalGrid N₂ hN₂) :
    rademacherKernelFun (embedGridSign N₂ hN₂ (flipGridSign ⟨y₀, hy₀⟩ η)) y₀ =
      if η ⟨y₀, hy₀⟩ then -1 else 1 := by
  classical
  rw [rademacherKernelFun_embedGridSign hN₂ _ hy₀]
  have hupd : flipGridSign ⟨y₀, hy₀⟩ η ⟨y₀, hy₀⟩ = !(η ⟨y₀, hy₀⟩) := by
    dsimp [flipGridSign]
    exact Function.update_self _ _ _
  cases h : η ⟨y₀, hy₀⟩ <;> simp [hupd, h]

private lemma rademacherKernelFun_embedGridSign_flip_ne {N₂ : ℕ} (hN₂ : 0 < N₂)
    (η : unitIntervalGrid N₂ hN₂ → Bool) {y₀ y : ℝ}
    (hy₀ : y₀ ∈ unitIntervalGrid N₂ hN₂) (hy : y ∈ unitIntervalGrid N₂ hN₂) (hne : y ≠ y₀) :
    rademacherKernelFun (embedGridSign N₂ hN₂ (flipGridSign ⟨y₀, hy₀⟩ η)) y =
      rademacherKernelFun (embedGridSign N₂ hN₂ η) y := by
  classical
  rw [rademacherKernelFun_embedGridSign hN₂ _ hy, rademacherKernelFun_embedGridSign hN₂ _ hy]
  have hp_ne : (⟨y, hy⟩ : unitIntervalGrid N₂ hN₂) ≠ ⟨y₀, hy₀⟩ := by
    intro h
    exact hne (congrArg Subtype.val h)
  simp [flipGridSign, hp_ne]

private lemma sum_sq_err_rademacher_ge {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hsub : unitIntervalGrid N₁ hN₁ ⊆ unitIntervalGrid N₂ hN₂)
    (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    {y₀ : ℝ} (hy₀ : y₀ ∈ unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁) :
    (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * (weightedMoment v) ^ 2 ≤
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
            (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v y₀ -
          (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y₀) ^ 2 := by
  rw [Finset.mem_sdiff] at hy₀
  obtain ⟨hy₀₂, hy₀₁⟩ := hy₀
  let p₀ : unitIntervalGrid N₂ hN₂ := ⟨y₀, hy₀₂⟩
  let trainOf : (unitIntervalGrid N₂ hN₂ → Bool) →
      (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :=
    fun η i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)
  have htrain_eq : ∀ η, trainOf (flipGridSign p₀ η) = trainOf η := by
    intro η
    refine funext fun i ↦ Prod.ext rfl (funext fun y ↦ ?_)
    simp only [trainOf, rankOneIntegralOp_toFun]
    have hne : y.1 ≠ y₀ := fun h ↦ hy₀₁ (h ▸ y.2)
    exact congrArg (· * weightedMoment (vs i))
      (rademacherKernelFun_embedGridSign_flip_ne hN₂ η hy₀₂ (hsub y.2) hne)
  let g : (unitIntervalGrid N₂ hN₂ → Bool) → ℝ := fun η ↦
    (Fhat (trainOf η) v y₀ -
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y₀) ^ 2
  have hbij : ∑ η : unitIntervalGrid N₂ hN₂ → Bool, g (flipGridSign p₀ η) =
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool, g η :=
    Fintype.sum_bijective (flipGridSign p₀) (flipGridSign_involutive p₀).bijective
      _ _ (fun _ ↦ rfl)
  have hpair : ∀ η, 2 * (weightedMoment v) ^ 2 ≤ g η + g (flipGridSign p₀ η) := by
    intro η
    simp only [g, htrain_eq η, rankOneIntegralOp_toFun,
      rademacherKernelFun_embedGridSign hN₂ η hy₀₂]
    change 2 * (weightedMoment v) ^ 2 ≤
      (Fhat (trainOf η) v y₀ - (if η ⟨y₀, hy₀₂⟩ then 1 else -1) * weightedMoment v) ^ 2 +
      (Fhat (trainOf η) v y₀ - rademacherKernelFun
        (embedGridSign N₂ hN₂ (flipGridSign ⟨y₀, hy₀₂⟩ η)) y₀ * weightedMoment v) ^ 2
    rw [rademacherKernelFun_embedGridSign_flip_self hN₂ η hy₀₂]
    set u := Fhat (trainOf η) v y₀
    set b := weightedMoment v
    cases η ⟨y₀, hy₀₂⟩ <;> simp <;> nlinarith [sq_nonneg u]
  have hsum_le : ∑ _η : unitIntervalGrid N₂ hN₂ → Bool, 2 * (weightedMoment v) ^ 2 ≤
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool, (g η + g (flipGridSign p₀ η)) :=
    Finset.sum_le_sum fun η _ ↦ hpair η
  rw [Finset.sum_add_distrib, hbij, ← two_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum_le
  linarith

private noncomputable def rademacherGridMSE
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (η : unitIntervalGrid N₂ hN₂ → Bool)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) : ℝ :=
  pointwiseGridMSE
    (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v)
    ((rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v)
    (unitIntervalGrid N₂ hN₂)

private lemma rademacherGridMSE_eq
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (η : unitIntervalGrid N₂ hN₂ → Bool)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    rademacherGridMSE hN₁ hN₂ n Fhat η vs v =
      pointwiseGridMSE
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
          (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v)
        ((rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v)
        (unitIntervalGrid N₂ hN₂) := rfl

private lemma rademacherGridMSE_nonneg
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (η : unitIntervalGrid N₂ hN₂ → Bool)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    0 ≤ rademacherGridMSE hN₁ hN₂ n Fhat η vs v := by
  rw [rademacherGridMSE_eq]
  exact pointwiseGridMSE_nonneg _ _ _

private lemma measurable_rademacherGridMSE
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (hFhat : Measurable (Function.uncurry Fhat))
    (η : unitIntervalGrid N₂ hN₂ → Bool) :
    Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) ×
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η p.1 p.2)) := by
  let trainOf : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) →
      (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :=
    fun vs i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)
  have htrain : Measurable trainOf := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.prodMk (measurable_pi_apply i) ?_
    refine measurable_pi_iff.mpr fun y ↦ ?_
    simp only [rankOneIntegralOp_toFun]
    exact (continuous_const.mul continuous_weightedMoment).measurable.comp (measurable_pi_apply i)
  have hpair : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) ×
      MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦ (trainOf p.1, p.2)) :=
    htrain.prodMap measurable_id
  simp_rw [rademacherGridMSE_eq, pointwiseGridMSE_eq]
  refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
  refine Finset.measurable_sum _ fun y _ ↦ ?_
  have h₁ : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) ×
      MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦ Fhat (trainOf p.1) p.2 y) :=
    ((measurable_pi_iff.mp hFhat) y).comp hpair
  have h₂ : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) ×
      MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun p.2 y) := by
    simp only [rankOneIntegralOp_toFun]
    exact (continuous_const.mul continuous_weightedMoment).measurable.comp measurable_snd
  exact (h₁.sub h₂).pow_const 2

private lemma sdiff_card_div_eq {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (hsub : unitIntervalGrid N₁ hN₁ ⊆ unitIntervalGrid N₂ hN₂) :
    ((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
        ((unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁).card : ℝ) =
      1 - 1 / (m : ℝ) := by
  have hle : N₁ ≤ N₂ := by
    simpa [card_unitIntervalGrid] using Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_unitIntervalGrid,
    card_unitIntervalGrid, Nat.cast_sub hle, hEq, Nat.cast_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  field_simp [hm_ne, hN₁_ne]

private lemma sum_rademacherGridMSE_ge
    {N₁ N₂ m : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
    {v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure} {a : ℝ} (ha : 0 < a)
    (hwm : a / 2 ≤ weightedMoment v) :
    (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) *
        ((a ^ 2 / 4) * (1 - 1 / (m : ℝ))) ≤
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool, rademacherGridMSE hN₁ hN₂ n Fhat η vs v := by
  have hsub : unitIntervalGrid N₁ hN₁ ⊆ unitIntervalGrid N₂ hN₂ :=
    unitIntervalGrid_subset_of_dvd hN₁ hN₂ hm hEq
  have hwm_sq : a ^ 2 / 4 ≤ (weightedMoment v) ^ 2 := by
    have ha2_nonneg : 0 ≤ a / 2 := by positivity
    have hsq : (a / 2) ^ 2 ≤ (weightedMoment v) ^ 2 := by gcongr
    linarith
  have h1 : ∑ _y₀ ∈ unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁,
      (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * (weightedMoment v) ^ 2 ≤
      ∑ y₀ ∈ unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁,
        ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
              (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v y₀ -
            (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y₀) ^ 2 :=
    Finset.sum_le_sum fun y₀ hy₀ ↦ sum_sq_err_rademacher_ge hN₁ hN₂ hsub n Fhat vs v hy₀
  have h2 : ∑ y₀ ∈ unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁,
        ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
              (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v y₀ -
            (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y₀) ^ 2 ≤
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
        ∑ y ∈ unitIntervalGrid N₂ hN₂,
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
              (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v y -
            (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _
  have h3 := le_trans h1 h2
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have hinv_nonneg : (0 : ℝ) ≤ ((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 hinv_nonneg
  simp_rw [rademacherGridMSE_eq, pointwiseGridMSE_eq, ← Finset.mul_sum]
  have hcard_pos : (0 : ℝ) ≤ (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) :=
    Nat.cast_nonneg _
  have hsdiff_nonneg : (0 : ℝ) ≤
      ((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
        ((unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁).card : ℝ) :=
    mul_nonneg hinv_nonneg (Nat.cast_nonneg _)
  calc
    (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) *
        ((a ^ 2 / 4) * (1 - 1 / (m : ℝ)))
        = (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) *
            ((a ^ 2 / 4) * (((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
              ((unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁).card : ℝ))) := by
          rw [sdiff_card_div_eq hN₁ hN₂ hm hEq hsub]
    _ ≤ (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) *
            ((weightedMoment v) ^ 2 * (((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
              ((unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁).card : ℝ))) := by
          gcongr
    _ = ((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
            (((unitIntervalGrid N₂ hN₂ \ unitIntervalGrid N₁ hN₁).card : ℝ) *
              ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) *
                (weightedMoment v) ^ 2)) := by
          ring
    _ ≤ ((unitIntervalGrid N₂ hN₂).card : ℝ)⁻¹ *
            ∑ η : unitIntervalGrid N₂ hN₂ → Bool, ∑ y ∈ unitIntervalGrid N₂ hN₂,
              (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
                  (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)) v y -
                (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y) ^ 2 := h4

private lemma measurable_rademacherGridMSE_right
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (hFhat : Measurable (Function.uncurry Fhat))
    (η : unitIntervalGrid N₂ hN₂ → Bool)
    (vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    Measurable (fun v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v)) := by
  let trainOf : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
      (unitIntervalGrid N₁ hN₁ → ℝ) :=
    fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun (vs i) y.1)
  have hpair : Measurable (fun v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦ (trainOf, v)) :=
    measurable_const.prodMk measurable_id
  simp_rw [rademacherGridMSE_eq, pointwiseGridMSE_eq]
  refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
  refine Finset.measurable_sum _ fun y _ ↦ ?_
  have h₁ : Measurable (fun v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦ Fhat trainOf v y) :=
    ((measurable_pi_iff.mp hFhat) y).comp hpair
  have h₂ : Measurable (fun v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      (rankOneIntegralOp (embedGridSign N₂ hN₂ η)).toFun v y) := by
    simp only [rankOneIntegralOp_toFun]
    exact (continuous_const.mul continuous_weightedMoment).measurable
  exact (h₁.sub h₂).pow_const 2

private lemma measurable_rademacherGridMSE_lintegral
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure)) [SFinite μ]
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (hFhat : Measurable (Function.uncurry Fhat))
    (η : unitIntervalGrid N₂ hN₂ → Bool) :
    Measurable (fun vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ) :=
  (measurable_rademacherGridMSE hN₁ hN₂ n Fhat hFhat η).lintegral_prod_right'

/-- Extended-nonnegative minimax lower bound: for any `N₁ ≥ 1`, `m ≥ 1` with `N₂ = m * N₁`,
`n : ℕ`, `a > 0`, probability measure `μ` supported on `a ≤ v ≤ 1`, and measurable `n`-sample
estimator `Fhat` observing outputs only on `Y₁ = unitIntervalGrid N₁ hN₁`, there exists
`G ∈ rankOneOperatorClass` whose expected test error on `Y₂ = unitIntervalGrid N₂ hN₂` is at
least `(a ^ 2 / 4) * (1 - 1 / m)`. -/
theorem impossibility_part_two_lintegral
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
    [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a)
    (hsupp : ∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, a ≤ v x ∧ v x ≤ 1)
    (N₁ N₂ m : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (hFhat : Measurable (Function.uncurry Fhat)) :
    ∃ G ∈ rankOneOperatorClass,
      ENNReal.ofReal ((a ^ 2 / 4) * (1 - 1 / (m : ℝ))) ≤
        ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
          gridErrorENNReal μ
            (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
            G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) := by
  let C : ℝ := (a ^ 2 / 4) * (1 - 1 / (m : ℝ))
  have hpt_bound : ∀ vs, ∀ᵐ v ∂μ,
      ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C) ≤
        ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
          ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) := by
    intro vs
    filter_upwards [hsupp] with v hv
    have hwm_ge : a / 2 ≤ weightedMoment v :=
      weightedMoment_ge_of_ae_ge (hv.mono fun _ hx ↦ hx.1)
    have hsum := sum_rademacherGridMSE_ge hN₁ hN₂ hm hEq n Fhat vs ha hwm_ge
    calc
      ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C)
          ≤ ENNReal.ofReal (∑ η : unitIntervalGrid N₂ hN₂ → Bool,
              rademacherGridMSE hN₁ hN₂ n Fhat η vs v) :=
            ENNReal.ofReal_le_ofReal hsum
      _ = ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
              ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) :=
            ENNReal.ofReal_sum_of_nonneg fun η _ ↦ rademacherGridMSE_nonneg hN₁ hN₂ n Fhat η vs v
  have hlin_v : ∀ vs,
      ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C) ≤
        ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
          ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ := by
    intro vs
    have hle := lintegral_mono_ae (hpt_bound vs)
    rw [lintegral_const, measure_univ, mul_one] at hle
    rw [lintegral_finsetSum Finset.univ
      (fun η _ ↦ measurable_rademacherGridMSE_right hN₁ hN₂ n Fhat hFhat η vs)] at hle
    exact hle
  have hlin_vs :
      ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C) ≤
        ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
          ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
            ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ
            ∂(Measure.pi fun _ ↦ μ) := by
    calc
      ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C)
          = ∫⁻ _ : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
              ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C)
              ∂(Measure.pi fun _ ↦ μ) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
              ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
                ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ
              ∂(Measure.pi fun _ ↦ μ) :=
            lintegral_mono hlin_v
      _ = ∑ η : unitIntervalGrid N₂ hN₂ → Bool,
              ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
                ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ
                ∂(Measure.pi fun _ ↦ μ) :=
            lintegral_finsetSum Finset.univ
              (fun η _ ↦ measurable_rademacherGridMSE_lintegral μ hN₁ hN₂ n Fhat hFhat η)
  let errPi : (unitIntervalGrid N₂ hN₂ → Bool) → ℝ≥0∞ := fun η ↦
    ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
      ∫⁻ v, ENNReal.ofReal (rademacherGridMSE hN₁ hN₂ n Fhat η vs v) ∂μ
      ∂(Measure.pi fun _ ↦ μ)
  have huniv_ne : (Finset.univ : Finset (unitIntervalGrid N₂ hN₂ → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨ηStar, _, hmax⟩ := Finset.exists_max_image Finset.univ errPi huniv_ne
  have hsum_max : ∑ η : unitIntervalGrid N₂ hN₂ → Bool, errPi η ≤
      (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) * errPi ηStar := by
    calc
      ∑ η : unitIntervalGrid N₂ hN₂ → Bool, errPi η
          ≤ ∑ _η : unitIntervalGrid N₂ hN₂ → Bool, errPi ηStar :=
            Finset.sum_le_sum fun η hη ↦ hmax η hη
      _ = (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) * errPi ηStar := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul_le : (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) * ENNReal.ofReal C ≤
      (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) * errPi ηStar := by
    have hcast :
        ENNReal.ofReal ((Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ) * C) =
          (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) * ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hcast ▸ le_trans hlin_vs hsum_max
  have hcard_pos : 0 < Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩
  have h0 : (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have htop : (Fintype.card (unitIntervalGrid N₂ hN₂ → Bool) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hstar_le : ENNReal.ofReal C ≤ errPi ηStar :=
    (ENNReal.mul_le_mul_iff_right h0 htop).mp hmul_le
  refine ⟨rankOneIntegralOp (embedGridSign N₂ hN₂ ηStar), ⟨_, rfl⟩, ?_⟩
  refine le_trans hstar_le (lintegral_mono fun vs ↦ ?_)
  rw [gridErrorENNReal_eq]
  rfl

/-- Bochner expected grid-error minimax lower bound: under the integrability hypotheses required
for the Bochner integrals to be finite, there exists `G ∈ rankOneOperatorClass` whose expected
test error on `unitIntervalGrid N₂ hN₂` is at least `(a ^ 2 / 4) * (1 - 1 / m)`. -/
theorem impossibility_part_two
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
    [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a)
    (hsupp : ∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, a ≤ v x ∧ v x ≤ 1)
    (N₁ N₂ m : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (n : ℕ)
    (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) →
        MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)
    (hFhat : Measurable (Function.uncurry Fhat))
    (hInt₁ : ∀ G ∈ rankOneOperatorClass, ∀ᵐ vs ∂(Measure.pi fun _ : Fin n ↦ μ),
      Integrable (fun v ↦ pointwiseGridMSE
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)) v)
        (G.toFun v) (unitIntervalGrid N₂ hN₂)) μ)
    (hInt₂ : ∀ G ∈ rankOneOperatorClass,
      Integrable (fun vs ↦ gridError μ
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
        G.toFun (unitIntervalGrid N₂ hN₂)) (Measure.pi fun _ : Fin n ↦ μ)) :
    ∃ G ∈ rankOneOperatorClass,
      (a ^ 2 / 4) * (1 - 1 / (m : ℝ)) ≤
        ∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
          gridError μ
            (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
            G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) := by
  obtain ⟨G, hG, hlin⟩ := impossibility_part_two_lintegral μ ha hsupp N₁ N₂ m hN₁ hN₂ hm hEq
    n Fhat hFhat
  refine ⟨G, hG, ?_⟩
  have hcongr :
      (fun vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
        ENNReal.ofReal (gridError μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂)))
        =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      (fun vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
        gridErrorENNReal μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂)) := by
    filter_upwards [hInt₁ G hG] with vs hvs
    exact ofReal_gridError_eq_gridErrorENNReal μ _ G.toFun (unitIntervalGrid N₂ hN₂) hvs
  have hnonneg : ∀ᵐ vs ∂(Measure.pi fun _ : Fin n ↦ μ),
      0 ≤ gridError μ
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
        G.toFun (unitIntervalGrid N₂ hN₂) :=
    ae_of_all _ fun _ ↦ gridError_nonneg μ _ G.toFun (unitIntervalGrid N₂ hN₂)
  have hofReal :
      ENNReal.ofReal (∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridError μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ)) =
      ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridErrorENNReal μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt₂ G hG) hnonneg]
    exact lintegral_congr_ae hcongr
  rw [← hofReal] at hlin
  have hint_nonneg : 0 ≤ ∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
      gridError μ
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
        G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) :=
    integral_nonneg fun _ ↦ gridError_nonneg μ _ G.toFun (unitIntervalGrid N₂ hN₂)
  exact (ENNReal.ofReal_le_ofReal_iff hint_nonneg).mp hlin

/-- Combined impossibility of zero-shot super-resolution: packages the rank-one operator class
`rankOneOperatorClass` (every `G ∈ rankOneOperatorClass` has rank `1` and operator norm at most
`1`), exact coarse-grid recovery from one sample via `singleSampleOperator ∈ rankOneOperatorClass`,
and the `(a ^ 2 / 4) * (1 - 1 / m)` lower bound on refined grids in both `ENNReal` and Bochner
formulations. -/
theorem impossibility_of_zeroShot_superResolution
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
    [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a)
    (hsupp : ∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, a ≤ v x ∧ v x ≤ 1) :
    (∀ G ∈ rankOneOperatorClass, G.IsRankOne ∧ G.opNorm ≤ 1) ∧
    (∀ G ∈ rankOneOperatorClass, ∀ (N₁ : ℕ) (hN₁ : 0 < N₁),
      (∀ sample, singleSampleOperator N₁ hN₁ sample ∈ rankOneOperatorClass) ∧
      (∀ᵐ v₁ ∂μ,
        gridError μ
          (singleSampleEstimator N₁ hN₁
            (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun v₁ y.1))
          G.toFun (unitIntervalGrid N₁ hN₁) = 0) ∧
      (∫ v₁,
        gridError μ
          (singleSampleEstimator N₁ hN₁
            (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun v₁ y.1))
          G.toFun (unitIntervalGrid N₁ hN₁) ∂μ = 0)) ∧
    (∀ (N₁ N₂ m : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂), 0 < m → N₂ = m * N₁ →
      ∀ (n : ℕ)
        (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
            (unitIntervalGrid N₁ hN₁ → ℝ)) →
            MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ),
        Measurable (Function.uncurry Fhat) →
        ∃ G ∈ rankOneOperatorClass,
          ENNReal.ofReal ((a ^ 2 / 4) * (1 - 1 / (m : ℝ))) ≤
            ∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
              gridErrorENNReal μ
                (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
                G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ)) ∧
    (∀ (N₁ N₂ m : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂), 0 < m → N₂ = m * N₁ →
      ∀ (n : ℕ)
        (Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
            (unitIntervalGrid N₁ hN₁ → ℝ)) →
            MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ),
        Measurable (Function.uncurry Fhat) →
        (∀ G ∈ rankOneOperatorClass, ∀ᵐ vs ∂(Measure.pi fun _ : Fin n ↦ μ),
          Integrable (fun v ↦ pointwiseGridMSE
            (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)) v)
            (G.toFun v) (unitIntervalGrid N₂ hN₂)) μ) →
        (∀ G ∈ rankOneOperatorClass,
          Integrable (fun vs ↦ gridError μ
            (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
            G.toFun (unitIntervalGrid N₂ hN₂)) (Measure.pi fun _ : Fin n ↦ μ)) →
        ∃ G ∈ rankOneOperatorClass,
          (a ^ 2 / 4) * (1 - 1 / (m : ℝ)) ≤
            ∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
              gridError μ
                (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
                G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro G ⟨ξ, rfl⟩
    exact ⟨rankOneIntegralOp_isRankOne ξ, rankOneIntegralOp_opNorm_le_one ξ⟩
  · exact fun G hG N₁ hN₁ ↦ impossibility_part_one μ ha hsupp hG N₁ hN₁
  · exact fun N₁ N₂ m hN₁ hN₂ hm hEq n Fhat hFhat ↦
      impossibility_part_two_lintegral μ ha hsupp N₁ N₂ m hN₁ hN₂ hm hEq n Fhat hFhat
  · exact fun N₁ N₂ m hN₁ hN₂ hm hEq n Fhat hFhat hInt₁ hInt₂ ↦
      impossibility_part_two μ ha hsupp N₁ N₂ m hN₁ hN₂ hm hEq n Fhat hFhat hInt₁ hInt₂

/-! ### 2. Compiling Counterexamples for Statement Discrepancies -/

/-- Counterexample showing why `a ≤ |v(x)| ≤ 1` in the lower bound must be `a ≤ v(x) ≤ 1`:
for `v₀(x) = if x < 1 / √2 then 1 else -1` and `μ = Measure.dirac v₀Lp`, we have
`1 ≤ |v₀(x)| ≤ 1` everywhere on `[0, 1)`, yet `weightedMoment v₀Lp = 0`, so every
`G ∈ rankOneOperatorClass` vanishes identically on `v₀Lp` and the zero estimator achieves `0`
test error on every grid. -/
theorem impossibility_abs_counterexample :
    ∃ (v₀ : ℝ → ℝ) (v₀Lp : MeasureTheory.Lp ℝ 2 unitIntervalMeasure),
      (∀ x ∈ Set.Ico (0 : ℝ) 1, 1 ≤ |v₀ x| ∧ |v₀ x| ≤ 1) ∧
      (∀ᵐ v ∂(Measure.dirac v₀Lp), ∀ᵐ x ∂unitIntervalMeasure, 1 ≤ |v x| ∧ |v x| ≤ 1) ∧
      weightedMoment v₀Lp = 0 ∧
      (∀ G ∈ rankOneOperatorClass, ∀ y : ℝ, G.toFun v₀Lp y = 0) ∧
      (∀ G ∈ rankOneOperatorClass, ∀ (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ),
        let μ := Measure.dirac v₀Lp
        let Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
            (unitIntervalGrid N₁ hN₁ → ℝ)) →
            MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ := fun _ _ _ ↦ 0
        Measurable (Function.uncurry Fhat) ∧
        gridError μ (fun _ _ ↦ 0) G.toFun (unitIntervalGrid N₂ hN₂) = 0 ∧
        ∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
          gridError μ
            (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
            G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) = 0) := by
  let c : ℝ := 1 / Real.sqrt 2
  let v₀ : ℝ → ℝ := fun x ↦ if x < c then 1 else -1
  have hv₀_abs : ∀ x : ℝ, |v₀ x| = 1 := by
    intro x
    dsimp [v₀]
    split_ifs <;> norm_num
  have hv₀_meas : Measurable v₀ :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hv₀_memLp : MemLp v₀ 2 unitIntervalMeasure :=
    MemLp.of_bound hv₀_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hv₀_abs x])
  let v₀Lp : MeasureTheory.Lp ℝ 2 unitIntervalMeasure := hv₀_memLp.toLp v₀
  have hwm : weightedMoment v₀Lp = 0 := by
    rw [weightedMoment_eq]
    have hcoe : (v₀Lp : ℝ →ₘ[unitIntervalMeasure] ℝ) =ᵐ[unitIntervalMeasure] v₀ :=
      MemLp.coeFn_toLp hv₀_memLp
    have hae_eq : (fun x ↦ x * v₀Lp x) =ᵐ[unitIntervalMeasure]
        fun x ↦ Set.indicator (Set.Iio c) (fun t ↦ 2 * t) x - x := by
      filter_upwards [hcoe] with x hx
      rw [hx]
      dsimp [v₀]
      by_cases hxc : x < c
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hxc), ite_eq_left hxc]
        ring
      · rw [Set.indicator_of_notMem (mt Set.mem_Iio.mp hxc), ite_eq_right hxc]
        ring
    rw [integral_congr_ae hae_eq]
    have hint_ind : Integrable (Set.indicator (Set.Iio c) (fun t : ℝ ↦ 2 * t))
        unitIntervalMeasure := by
      rw [integrable_indicator_iff measurableSet_Iio]
      exact (memLp_const (p := 2) (2 : ℝ)).integrable_mul (q := 2)
        (memLp_id_unitInterval.restrict (Set.Iio c))
    have hint_id : Integrable (fun x : ℝ ↦ x) unitIntervalMeasure :=
      memLp_id_unitInterval.integrable one_le_two
    rw [integral_sub hint_ind hint_id, integral_indicator measurableSet_Iio,
      unitIntervalMeasure_eq, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hinter : Set.Ico (0 : ℝ) 1 ∩ Set.Iio c = Set.Ico (0 : ℝ) c := by
      rw [Set.Ico_inter_Iio, min_eq_right hc_lt.le]
    have hid₂ : ∫ x in Set.Ico (0 : ℝ) 1, x ∂volume = 1 / 2 := by
      rw [← unitIntervalMeasure_eq, integral_id_unitInterval]
    rw [hinter, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc_pos.le,
      intervalIntegral.integral_const_mul, integral_id, hid₂]
    have hc_sq : c ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hc_sq]
    norm_num
  have hG_zero : ∀ G ∈ rankOneOperatorClass, ∀ y : ℝ, G.toFun v₀Lp y = 0 := by
    rintro G ⟨ξ, rfl⟩ y
    rw [rankOneIntegralOp_toFun, hwm, mul_zero]
  refine ⟨v₀, v₀Lp, ?_, ?_, hwm, hG_zero, ?_⟩
  · intro x _
    rw [hv₀_abs x]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [ae_dirac_eq, eventually_pure]
    filter_upwards [MemLp.coeFn_toLp hv₀_memLp] with x hx
    rw [hx, hv₀_abs x]
    exact ⟨le_rfl, le_rfl⟩
  · rintro G hG N₁ N₂ hN₁ hN₂ n
    have hG0 : G.toFun v₀Lp = fun _ ↦ 0 := funext (hG_zero G hG)
    refine ⟨measurable_const, ?_, ?_⟩
    · rw [gridError_eq, integral_dirac _ v₀Lp, hG0, pointwiseGridMSE_self]
    · have hgrid0 : gridError (Measure.dirac v₀Lp) (fun _ _ ↦ (0 : ℝ)) G.toFun
          (unitIntervalGrid N₂ hN₂) = 0 := by
        rw [gridError_eq, integral_dirac _ v₀Lp, hG0, pointwiseGridMSE_self]
      simp [hgrid0]

/-- Counterexample showing why `∃ G ∈ rankOneOperatorClass` cannot precede `∀ Fhat` in the
minimax lower bound: for every fixed `G ∈ rankOneOperatorClass`, the constant-in-samples estimator
`Fhat := fun _ v y ↦ G.toFun v y` is measurable and achieves `0` test error on any grid. -/
theorem impossibility_fixed_G_counterexample
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
    (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ) :
    (∀ G ∈ rankOneOperatorClass,
      let Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) →
          MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ := fun _ v y ↦ G.toFun v y
      Measurable (Function.uncurry Fhat) ∧
      (∀ samples, gridError μ (Fhat samples) G.toFun (unitIntervalGrid N₂ hN₂) = 0) ∧
      (∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridError μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) = 0) ∧
      (∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridErrorENNReal μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) = 0)) ∧
    (∀ {a : ℝ} {m : ℕ}, 0 < a → 1 < m →
      ¬ ∃ G ∈ rankOneOperatorClass,
        ∀ Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
            (unitIntervalGrid N₁ hN₁ → ℝ)) →
            MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ,
          Measurable (Function.uncurry Fhat) →
          (a ^ 2 / 4) * (1 - 1 / (m : ℝ)) ≤
            ∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
              gridError μ
                (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
                G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ)) := by
  have hfirst : ∀ G ∈ rankOneOperatorClass,
      let Fhat : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) →
          MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ := fun _ v y ↦ G.toFun v y
      Measurable (Function.uncurry Fhat) ∧
      (∀ samples, gridError μ (Fhat samples) G.toFun (unitIntervalGrid N₂ hN₂) = 0) ∧
      (∫ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridError μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) = 0) ∧
      (∫⁻ vs : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        gridErrorENNReal μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid N₂ hN₂) ∂(Measure.pi fun _ ↦ μ) = 0) := by
    rintro G ⟨ξ, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine measurable_pi_iff.mpr fun y ↦ ?_
      simp only [rankOneIntegralOp_toFun]
      exact (continuous_const.mul continuous_weightedMoment).measurable.comp measurable_snd
    · intro samples
      simp_rw [gridError_eq, pointwiseGridMSE_self, integral_zero]
    · simp_rw [gridError_eq, pointwiseGridMSE_self, integral_zero]
    · simp_rw [gridErrorENNReal_eq, pointwiseGridMSE_self, ENNReal.ofReal_zero, lintegral_zero]
  refine ⟨hfirst, ?_⟩
  rintro a m ha hm ⟨G, hG, hforall⟩
  obtain ⟨hmeas, _, hint, _⟩ := hfirst G hG
  have hle := hforall _ hmeas
  rw [hint] at hle
  have hm_gt : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
  have hpos : 0 < (a ^ 2 / 4) * (1 - 1 / (m : ℝ)) := by
    have h1 : 0 < 1 - 1 / (m : ℝ) := sub_pos.mpr (div_lt_one (by positivity) |>.mpr hm_gt)
    positivity
  linarith

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- Intended-domain non-vacuity witness for the impossibility theorem: exhibits a non-constant
`L²([0, 1))` input `v₁(x) = (1 + x) / 2` with `(1 / 2) ≤ v₁ x ≤ 1`, `μ = Measure.dirac v₁Lp`,
`N₁ = 2`, `m = 2`, `N₂ = 4`, `n = 1`, and the single-sample estimator `Fhat`, jointly satisfying
all hypotheses of `impossibility_of_zeroShot_superResolution` and `impossibility_part_two` and
producing a rank-one operator `G ∈ rankOneOperatorClass` with zero coarse-grid error yet expected
refined-grid error at least `1 / 32`. -/
theorem impossibility_nonvacuity_witness :
    ∃ (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
      (v₁ : ℝ → ℝ) (v₁Lp : MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
      (Fhat : (Fin 1 → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid 2 (by decide : 0 < (2 : ℕ)) → ℝ)) →
          MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      v₁ 0 ≠ v₁ (1 / 2) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, (1 / 2 : ℝ) ≤ v₁ x ∧ v₁ x ≤ 1) ∧
      (∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, (1 / 2 : ℝ) ≤ v x ∧ v x ≤ 1) ∧
      Measurable (Function.uncurry Fhat) ∧
      (∀ G ∈ rankOneOperatorClass, ∀ᵐ vs ∂(Measure.pi fun _ : Fin 1 ↦ μ),
        Integrable (fun v ↦ pointwiseGridMSE
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid 2 (by decide : 0 < (2 : ℕ)) ↦
            G.toFun (vs i) y.1)) v)
          (G.toFun v) (unitIntervalGrid 4 (by decide : 0 < (4 : ℕ)))) μ) ∧
      (∀ G ∈ rankOneOperatorClass,
        Integrable (fun vs ↦ gridError μ
          (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid 2 (by decide : 0 < (2 : ℕ)) ↦
            G.toFun (vs i) y.1)))
          G.toFun (unitIntervalGrid 4 (by decide : 0 < (4 : ℕ))))
          (Measure.pi fun _ : Fin 1 ↦ μ)) ∧
      ∃ G ∈ rankOneOperatorClass,
        (∫ v₁',
          gridError μ
            (singleSampleEstimator 2 (by decide : 0 < (2 : ℕ))
              (v₁', fun y : unitIntervalGrid 2 (by decide : 0 < (2 : ℕ)) ↦ G.toFun v₁' y.1))
            G.toFun (unitIntervalGrid 2 (by decide : 0 < (2 : ℕ))) ∂μ = 0) ∧
        ((1 / 2 : ℝ) ^ 2 / 4) * (1 - 1 / (2 : ℝ)) ≤
          ∫ vs : Fin 1 → MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
            gridError μ
              (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid 2 (by decide : 0 < (2 : ℕ)) ↦
                G.toFun (vs i) y.1)))
              G.toFun (unitIntervalGrid 4 (by decide : 0 < (4 : ℕ)))
              ∂(Measure.pi fun _ ↦ μ) := by
  let hN₁ : 0 < (2 : ℕ) := by decide
  let hN₂ : 0 < (4 : ℕ) := by decide
  let hm : 0 < (2 : ℕ) := by decide
  let v₁ : ℝ → ℝ := fun x ↦ (1 + x) / 2
  have hv₁_bounds : ∀ x ∈ Set.Ico (0 : ℝ) 1, (1 / 2 : ℝ) ≤ v₁ x ∧ v₁ x ≤ 1 := by
    intro x hx
    dsimp [v₁]
    constructor <;> linarith [hx.1, hx.2]
  have hv₁_meas : Measurable v₁ := (measurable_const.add measurable_id).div_const 2
  have hv₁_memLp : MemLp v₁ 2 unitIntervalMeasure := by
    refine MemLp.of_bound hv₁_meas.aestronglyMeasurable 1 ?_
    rw [unitIntervalMeasure_eq]
    refine ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ?_
    have hb := hv₁_bounds x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hb.1])]
    exact hb.2
  let v₁Lp : MeasureTheory.Lp ℝ 2 unitIntervalMeasure := hv₁_memLp.toLp v₁
  let μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure) := Measure.dirac v₁Lp
  let Fhat : (Fin 1 → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
      (unitIntervalGrid 2 hN₁ → ℝ)) →
      MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ :=
    fun samples ↦ singleSampleEstimator 2 hN₁ (samples 0)
  have hne_val : v₁ 0 ≠ v₁ (1 / 2) := by
    dsimp [v₁]
    norm_num
  have hsupp : ∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, (1 / 2 : ℝ) ≤ v x ∧ v x ≤ 1 := by
    simp only [μ, ae_dirac_eq, eventually_pure]
    have hae_ico : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_eq]
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [MemLp.coeFn_toLp hv₁_memLp, hae_ico] with x hx hxIco
    rw [hx]
    exact hv₁_bounds x hxIco
  have hFhat : Measurable (Function.uncurry Fhat) :=
    measurable_singleSampleEstimator 2 hN₁ 1 0
  have hInt₁ : ∀ G ∈ rankOneOperatorClass, ∀ᵐ vs ∂(Measure.pi fun _ : Fin 1 ↦ μ),
      Integrable (fun v ↦ pointwiseGridMSE
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid 2 hN₁ ↦ G.toFun (vs i) y.1)) v)
        (G.toFun v) (unitIntervalGrid 4 hN₂)) μ := by
    rintro G ⟨ξ, rfl⟩
    exact ae_of_all _ fun _ ↦ integrable_dirac eNorm_lt_top
  have hInt₂ : ∀ G ∈ rankOneOperatorClass,
      Integrable (fun vs ↦ gridError μ
        (Fhat (fun i ↦ (vs i, fun y : unitIntervalGrid 2 hN₁ ↦ G.toFun (vs i) y.1)))
        G.toFun (unitIntervalGrid 4 hN₂)) (Measure.pi fun _ : Fin 1 ↦ μ) := by
    rintro G ⟨ξ, rfl⟩
    have hpi : (Measure.pi fun _ : Fin 1 ↦ μ) = Measure.dirac (fun _ : Fin 1 ↦ v₁Lp) := by
      refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ μ) fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases hx : ∀ i : Fin 1, v₁Lp ∈ s i
      · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr hx)]
        refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hx i)]
        rfl
      · push Not at hx
        obtain ⟨i₀, hi₀⟩ := hx
        rw [Set.indicator_of_notMem (mt Set.mem_univ_pi.mp (not_forall.mpr ⟨i₀, hi₀⟩))]
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]
    rw [hpi]
    exact integrable_dirac eNorm_lt_top
  obtain ⟨G, hG, hlb⟩ := impossibility_part_two μ (by norm_num : (0 : ℝ) < 1 / 2) hsupp
    2 4 2 hN₁ hN₂ hm rfl 1 Fhat hFhat hInt₁ hInt₂
  obtain ⟨_, _, htrain0⟩ := impossibility_part_one μ (by norm_num : (0 : ℝ) < 1 / 2) hsupp hG 2 hN₁
  exact ⟨μ, v₁, v₁Lp, Fhat, Measure.dirac.isProbabilityMeasure, hne_val, hv₁_bounds, hsupp,
    hFhat, hInt₁, hInt₂, G, hG, htrain0, hlb⟩

end Papers.arxiv_2606_00296

end
