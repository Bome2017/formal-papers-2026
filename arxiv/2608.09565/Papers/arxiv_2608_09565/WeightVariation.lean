module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_09565.Defs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Temporal Weight Variation, Drift Summations, and Iteration Complexity

Closed-form and recursive properties of stationary-kernel and uniform-shrinkage temporal weights,
the simplex weight-variation identity, monotone weight non-increase, linear-recursion convergence,
summation bounds for canonical temporal weighting rules, and iteration-budget asymptotics for
`arXiv:2608.09565v1` under standard Lean axioms.

## Source correspondence

- `discountedWeights_apply_of_mem`, `windowedUniformWeights_apply_of_le`,
  `windowedDiscountedWeights_apply_of_le`, `weightedGlobalLoss_shrinkageWeights_succ`,
  `stackedWeightedLoss_shrinkageWeights_succ`, `shrinkageWeights_eq_uniformWeights`,
  `shrinkageWeights_eq_discountedWeights`, `shrinkageWeights_pos`,
  `gradient_stackedWeightedLoss_of_shrinkage_step`: temporal weight closed forms and recursive
  objective/gradient identities (`\label{sec:weights}`, `\label{eq:exp_disc_weights}`,
  `\label{eq:window_uniform_weights}`, `\label{eq:window_discounted_weights}`,
  `\label{eq:uniform_shrinkage_recursion}`, `\label{eq:beta_weights_closed_form}`).
- `weightIncreaseSum`, `sum_abs_weight_sub_eq`, `weightIncreaseSum_eq_zero_of_le`,
  `shrinkageWeights_succ_le`, `kernelWeights_succ_le_of_antitone`: weight-variation identity and
  monotone old-weight vanishing (`\label{lem:weight_variation_identity}`,
  `\label{eq:weight_variation_identity}`).
- `tendsto_linear_recursion`, `tendsto_linear_recursion_eventually`: convergent linear recursion
  (`\label{lemma:convergent_seq}`, `\label{eq:linear_recursion_convergent}`).
- `uniformDriftSum`, `uniformThreshold`, `uniformSumConst`, `uniformDriftSum_le`,
  `tendsto_uniformDriftSum`, `discountedDriftSum`, `discountedThreshold`, `discountedSumConst`,
  `discountedDriftSum_le`, `tendsto_discountedDriftSum`, `sum_pow_Ico_sub`,
  `exists_windowedUniform_cutoff`, `exists_windowedDiscounted_cutoff`,
  `iteration_budget_sufficient`, `isTheta_iteration_budget_fixed_stepsize`,
  `isTheta_iteration_budget_linear_stepsize`: drift summations, finite-window cutoffs, and
  iteration-complexity scaling (`\label{thm:TE_uniform}`, `\label{thm:TE_discounted}`,
  `\label{thm:TE_window_discounted}`, `\label{cor:TE_window_uniform}`, `\label{eq:E_disc_eps}`,
  `\label{eq:E_wd_eps}`, `\label{eq:E_wu_eps}`).
-/

public section

namespace Papers.arxiv_2608_09565

open Filter Asymptotics
open scoped Topology

/-! ### Closed-form and recursive properties of temporal weights -/

theorem uniformWeights_self {t : ℕ} (ht : 1 ≤ t) : uniformWeights t t = 1 / (t : ℝ) :=
  uniformWeights_apply_of_mem ht le_rfl

private theorem kernelSum_geom_eq {γ : ℝ} (hγ : γ ≠ 1) (t : ℕ) :
    kernelSum (fun k ↦ γ ^ k) t = (1 - γ ^ t) / (1 - γ) := by
  rw [kernelSum_def, geom_sum_eq hγ]
  have : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ; have : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  field_simp; ring

theorem discountedWeights_apply_of_mem {γ : ℝ} (hγ : γ ≠ 1) {t i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) :
    discountedWeights γ t i = (1 - γ) * γ ^ (t - i) / (1 - γ ^ t) := by
  rw [discountedWeights_def, kernelWeights_of_le _ hi hit, kernelSum_geom_eq hγ,
    div_div_eq_mul_div, mul_comm]

theorem discountedWeights_self {γ : ℝ} (hγ : γ ≠ 1) {t : ℕ} (ht : 1 ≤ t) :
    discountedWeights γ t t = (1 - γ) / (1 - γ ^ t) := by
  simp [discountedWeights_apply_of_mem hγ ht le_rfl]

private theorem kernelSum_window_eq {f : ℕ → ℝ} {m t : ℕ} (hmt : m ≤ t) :
    kernelSum (fun k ↦ if k < m then f k else 0) t = ∑ k ∈ Finset.range m, f k := by
  rw [kernelSum_def, ← Finset.sum_subset (Finset.range_mono hmt)]
  · exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h
  · intro k _ hkm; exact ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hkm

theorem windowedUniformWeights_apply_of_le {m t : ℕ} (hmt : m ≤ t) (i : ℕ) :
    windowedUniformWeights m t i = if t - m + 1 ≤ i ∧ i ≤ t then 1 / (m : ℝ) else 0 := by
  rw [windowedUniformWeights_def, kernelWeights_apply, kernelSum_window_eq hmt]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  by_cases h1 : 1 ≤ i ∧ i ≤ t
  · by_cases h2 : t - i < m
    · have h3 : t - m + 1 ≤ i ∧ i ≤ t := ⟨by omega, h1.2⟩
      simp only [h1, h2, h3, ↓reduceIte]
    · have h3 : ¬t - m + 1 ≤ i := by omega
      simp only [h1.1, h1.2, h2, h3, and_self, false_and, ↓reduceIte, zero_div]
  · have h3 : ¬(t - m + 1 ≤ i ∧ i ≤ t) := by omega
    simp only [h1, h3, ↓reduceIte]

theorem windowedUniformWeights_self_of_le {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    windowedUniformWeights m t t = 1 / (m : ℝ) := by
  rw [windowedUniformWeights_apply_of_le hmt]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl⟩ h

theorem windowedUniformWeights_eq_uniformWeights_of_le {m t : ℕ} (hmt : t ≤ m) (i : ℕ) :
    windowedUniformWeights m t i = uniformWeights t i := by
  rw [windowedUniformWeights_def, uniformWeights_def, kernelWeights_apply, kernelWeights_apply]
  have hsum : kernelSum (fun k ↦ if k < m then (1 : ℝ) else 0) t = kernelSum (fun _ ↦ 1) t := by
    rw [kernelSum_def, kernelSum_def]
    exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le (Finset.mem_range.mp hk) hmt) h
  by_cases h1 : 1 ≤ i ∧ i ≤ t
  · have h2 : t - i < m := by omega
    simp [h1, h2, hsum]
  · simp [h1]

theorem windowedDiscountedWeights_apply_of_le {γ : ℝ} (hγ : γ ≠ 1) {m t : ℕ}
    (hmt : m ≤ t) (i : ℕ) :
    windowedDiscountedWeights γ m t i =
      if t - m + 1 ≤ i ∧ i ≤ t then (1 - γ) * γ ^ (t - i) / (1 - γ ^ m) else 0 := by
  rw [windowedDiscountedWeights_def, kernelWeights_apply, kernelSum_window_eq hmt,
    ← kernelSum_def, kernelSum_geom_eq hγ]
  by_cases h1 : 1 ≤ i ∧ i ≤ t
  · by_cases h2 : t - i < m
    · have h3 : t - m + 1 ≤ i ∧ i ≤ t := ⟨by omega, h1.2⟩
      simp only [h1, h2, h3, ↓reduceIte, div_div_eq_mul_div, mul_comm]
    · have h3 : ¬t - m + 1 ≤ i := by omega
      simp only [h1.1, h1.2, h2, h3, and_self, false_and, ↓reduceIte, zero_div]
  · have h3 : ¬(t - m + 1 ≤ i ∧ i ≤ t) := by omega
    simp only [h1, h3, ↓reduceIte]

theorem windowedDiscountedWeights_self_of_le {γ : ℝ} (hγ : γ ≠ 1) {m t : ℕ}
    (hm : 1 ≤ m) (hmt : m ≤ t) :
    windowedDiscountedWeights γ m t t = (1 - γ) / (1 - γ ^ m) := by
  rw [windowedDiscountedWeights_apply_of_le hγ hmt]
  have h : t - m + 1 ≤ t ∧ t ≤ t := ⟨by omega, le_rfl⟩
  simp [h]

theorem windowedDiscountedWeights_eq_discountedWeights_of_le (γ : ℝ) {m t : ℕ}
    (hmt : t ≤ m) (i : ℕ) :
    windowedDiscountedWeights γ m t i = discountedWeights γ t i := by
  rw [windowedDiscountedWeights_def, discountedWeights_def, kernelWeights_apply,
    kernelWeights_apply]
  have hsum : kernelSum (fun k ↦ if k < m then γ ^ k else 0) t = kernelSum (fun k ↦ γ ^ k) t := by
    rw [kernelSum_def, kernelSum_def]
    exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le (Finset.mem_range.mp hk) hmt) h
  by_cases h1 : 1 ≤ i ∧ i ≤ t
  · have h2 : t - i < m := by omega
    simp [h1, h2, hsum]
  · simp [h1]

/-! ### Uniform-shrinkage recursion, recoveries, positivity, and gradient identity -/

private theorem Icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem weightedGlobalLoss_succ_of_shrinkage_step {N d : ℕ}
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ) (t : ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i = (1 - a (t + 1) (t + 1)) * a t i)
    (w : LocalVec d) :
    weightedGlobalLoss ℓ a (t + 1) w =
      (1 - a (t + 1) (t + 1)) * weightedGlobalLoss ℓ a t w +
        a (t + 1) (t + 1) * centralizedLoss ℓ (t + 1) w := by
  rw [weightedGlobalLoss_apply, weightedGlobalLoss_apply, Icc_one_succ,
    Finset.sum_insert (by simp), Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [ha i hi, mul_assoc]

theorem stackedWeightedLoss_succ_of_shrinkage_step {N d : ℕ}
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ) (t : ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i = (1 - a (t + 1) (t + 1)) * a t i)
    (w : StackedVec N d) :
    stackedWeightedLoss ℓ a (t + 1) w =
      (1 - a (t + 1) (t + 1)) * stackedWeightedLoss ℓ a t w +
        a (t + 1) (t + 1) * stackedInstantLoss ℓ (t + 1) w := by
  rw [stackedWeightedLoss_apply, stackedWeightedLoss_apply, Icc_one_succ,
    Finset.sum_insert (by simp), Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [ha i hi, mul_assoc]

theorem shrinkageWeights_shrinkage_step (β : ℕ → ℝ) (t : ℕ) :
    ∀ i ∈ Finset.Icc 1 t, shrinkageWeights β (t + 1) i =
      (1 - shrinkageWeights β (t + 1) (t + 1)) * shrinkageWeights β t i := fun i hi ↦ by
  rw [shrinkageWeights_self β (by omega)]
  exact shrinkageWeights_succ_of_le β (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2

theorem weightedGlobalLoss_shrinkageWeights_succ {N d : ℕ}
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (β : ℕ → ℝ) (t : ℕ) (w : LocalVec d) :
    weightedGlobalLoss ℓ (shrinkageWeights β) (t + 1) w =
      (1 - β (t + 1)) * weightedGlobalLoss ℓ (shrinkageWeights β) t w +
        β (t + 1) * centralizedLoss ℓ (t + 1) w := by
  simpa [shrinkageWeights_self β (show 1 ≤ t + 1 by omega)] using
    weightedGlobalLoss_succ_of_shrinkage_step ℓ (shrinkageWeights β) t
      (shrinkageWeights_shrinkage_step β t) w

theorem stackedWeightedLoss_shrinkageWeights_succ {N d : ℕ}
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (β : ℕ → ℝ) (t : ℕ) (w : StackedVec N d) :
    stackedWeightedLoss ℓ (shrinkageWeights β) (t + 1) w =
      (1 - β (t + 1)) * stackedWeightedLoss ℓ (shrinkageWeights β) t w +
        β (t + 1) * stackedInstantLoss ℓ (t + 1) w := by
  simpa [shrinkageWeights_self β (show 1 ≤ t + 1 by omega)] using
    stackedWeightedLoss_succ_of_shrinkage_step ℓ (shrinkageWeights β) t
      (shrinkageWeights_shrinkage_step β t) w

theorem shrinkageWeights_eq_uniformWeights :
    shrinkageWeights (fun t : ℕ ↦ 1 / (t : ℝ)) = uniformWeights := by
  ext t i; by_cases hi : 1 ≤ i ∧ i ≤ t
  · rcases hi with ⟨hi1, hit⟩
    induction t, hit using Nat.le_induction with
    | base => rw [shrinkageWeights_self _ hi1, uniformWeights_self hi1]
    | succ t hit ih =>
      rw [shrinkageWeights_succ_of_le _ hi1 hit, ih, uniformWeights_apply_of_mem hi1 hit,
        uniformWeights_apply_of_mem hi1 (by omega)]
      have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
  · simp [shrinkageWeights_apply, uniformWeights_def, kernelWeights_apply, hi]

theorem shrinkageWeights_eq_discountedWeights {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    shrinkageWeights (fun t : ℕ ↦ (1 - γ) / (1 - γ ^ t)) = discountedWeights γ := by
  have hne : γ ≠ 1 := hγ1.ne
  ext t i; by_cases hi : 1 ≤ i ∧ i ≤ t
  · rcases hi with ⟨hi1, hit⟩
    induction t, hit using Nat.le_induction with
    | base => rw [shrinkageWeights_self _ hi1, discountedWeights_self hne hi1]
    | succ t hit ih =>
      rw [shrinkageWeights_succ_of_le _ hi1 hit, ih, discountedWeights_apply_of_mem hne hi1 hit,
        discountedWeights_apply_of_mem hne hi1 (by omega)]
      have : 1 - γ ^ t ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0 hγ1 (by omega)).ne'
      have : 1 - γ ^ (t + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0 hγ1 (by omega)).ne'
      have hsub : t + 1 - i = (t - i) + 1 := by omega
      field_simp; rw [hsub, pow_succ, pow_succ]; ring
  · simp [shrinkageWeights_apply, discountedWeights_def, kernelWeights_apply, hi]

theorem shrinkageWeights_pos {β : ℕ → ℝ} (hβ1 : 0 < β 1)
    (hβ : ∀ t, 2 ≤ t → 0 < β t ∧ β t < 1) {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    0 < shrinkageWeights β t i := by
  rw [shrinkageWeights_of_le β hi hit]
  have hbi : 0 < β i := by
    by_cases hi1 : i = 1
    · rw [hi1]; exact hβ1
    · exact (hβ i (by omega)).1
  exact mul_pos hbi (Finset.prod_pos fun k hk ↦ by
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    linarith [(hβ k hk2).2])

theorem uniformWeights_shrinkage_step (t : ℕ) :
    ∀ i ∈ Finset.Icc 1 t,
      uniformWeights (t + 1) i = (1 - uniformWeights (t + 1) (t + 1)) * uniformWeights t i := by
  rw [← shrinkageWeights_eq_uniformWeights]; exact shrinkageWeights_shrinkage_step _ t

theorem discountedWeights_shrinkage_step {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (t : ℕ) :
    ∀ i ∈ Finset.Icc 1 t, discountedWeights γ (t + 1) i =
      (1 - discountedWeights γ (t + 1) (t + 1)) * discountedWeights γ t i := by
  rw [← shrinkageWeights_eq_discountedWeights hγ0 hγ1]; exact shrinkageWeights_shrinkage_step _ t

theorem windowedUniformWeights_shrinkage_step {m t : ℕ} (hmt : t + 1 ≤ m) :
    ∀ i ∈ Finset.Icc 1 t, windowedUniformWeights m (t + 1) i =
      (1 - windowedUniformWeights m (t + 1) (t + 1)) * windowedUniformWeights m t i := fun i hi ↦ by
  rw [windowedUniformWeights_eq_uniformWeights_of_le hmt,
    windowedUniformWeights_eq_uniformWeights_of_le hmt,
    windowedUniformWeights_eq_uniformWeights_of_le (by omega)]
  exact uniformWeights_shrinkage_step t i hi

theorem windowedDiscountedWeights_shrinkage_step {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {m t : ℕ} (hmt : t + 1 ≤ m) :
    ∀ i ∈ Finset.Icc 1 t, windowedDiscountedWeights γ m (t + 1) i =
      (1 - windowedDiscountedWeights γ m (t + 1) (t + 1)) *
        windowedDiscountedWeights γ m t i := fun i hi ↦ by
  rw [windowedDiscountedWeights_eq_discountedWeights_of_le γ hmt,
    windowedDiscountedWeights_eq_discountedWeights_of_le γ hmt,
    windowedDiscountedWeights_eq_discountedWeights_of_le γ (by omega)]
  exact discountedWeights_shrinkage_step hγ0 hγ1 t i hi

private theorem differentiableAt_stackedInstantLoss {N d : ℕ}
    {ℓ : Fin N → ℕ → LocalVec d → ℝ} {t : ℕ} {w : StackedVec N d}
    (hdiff : ∀ n : Fin N, DifferentiableAt ℝ (ℓ n t) (blockProj n w)) :
    DifferentiableAt ℝ (stackedInstantLoss ℓ t) w := by
  rw [stackedInstantLoss_def]
  exact DifferentiableAt.fun_sum fun n _ ↦ (hdiff n).comp w (blockProj n).differentiableAt

private theorem differentiableAt_stackedWeightedLoss {N d : ℕ}
    {ℓ : Fin N → ℕ → LocalVec d → ℝ} (a : ℕ → ℕ → ℝ) {t : ℕ} {w : StackedVec N d}
    (hdiff : ∀ n i, 1 ≤ i → i ≤ t → DifferentiableAt ℝ (ℓ n i) (blockProj n w)) :
    DifferentiableAt ℝ (stackedWeightedLoss ℓ a t) w := by
  rw [stackedWeightedLoss_def]
  exact DifferentiableAt.fun_sum fun i hi ↦
    (differentiableAt_stackedInstantLoss fun n ↦
      hdiff n i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).const_mul (a t i)

private theorem gradient_linear_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (c₁ c₂ : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c₁ * f y + c₂ * g y) x = c₁ • gradient f x + c₂ • gradient g x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_add, map_smul, map_smul, toDual_gradient, toDual_gradient, toDual_gradient]
  change fderiv ℝ ((fun y ↦ c₁ * f y) + (fun y ↦ c₂ * g y)) x = _
  rw [fderiv_add (hf.const_mul c₁) (hg.const_mul c₂), fderiv_const_mul hf, fderiv_const_mul hg]

theorem gradient_stackedWeightedLoss_of_shrinkage_step {N d : ℕ}
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (a : ℕ → ℕ → ℝ) (t : ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i = (1 - a (t + 1) (t + 1)) * a t i)
    (w : StackedVec N d)
    (hdiff : ∀ n i, 1 ≤ i → i ≤ t + 1 → DifferentiableAt ℝ (ℓ n i) (blockProj n w)) :
    gradient (stackedWeightedLoss ℓ a (t + 1)) w - gradient (stackedWeightedLoss ℓ a t) w =
      a (t + 1) (t + 1) •
        (gradient (stackedInstantLoss ℓ (t + 1)) w - gradient (stackedWeightedLoss ℓ a t) w) := by
  have hfun : stackedWeightedLoss ℓ a (t + 1) = fun y ↦
      (1 - a (t + 1) (t + 1)) * stackedWeightedLoss ℓ a t y +
        a (t + 1) (t + 1) * stackedInstantLoss ℓ (t + 1) y :=
    funext (stackedWeightedLoss_succ_of_shrinkage_step ℓ a t ha)
  have hf : DifferentiableAt ℝ (stackedWeightedLoss ℓ a t) w :=
    differentiableAt_stackedWeightedLoss a fun n i hi1 hit ↦ hdiff n i hi1 (by omega)
  have hg : DifferentiableAt ℝ (stackedInstantLoss ℓ (t + 1)) w :=
    differentiableAt_stackedInstantLoss fun n ↦ hdiff n (t + 1) (by omega) le_rfl
  rw [hfun, gradient_linear_comb _ _ hf hg]; module

/-! ### Weight-variation identity and monotone old weights -/

/-- Total positive weight increase $I_t = \sum_{i=1}^t (a_i(t+1) - a_i(t))_+$ across past steps. -/
noncomputable def weightIncreaseSum (a : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, max (a (t + 1) i - a t i) 0
theorem weightIncreaseSum_def (a : ℕ → ℕ → ℝ) :
    weightIncreaseSum a = fun t : ℕ ↦ ∑ i ∈ Finset.Icc 1 t, max (a (t + 1) i - a t i) 0 := by rfl
@[simp] theorem weightIncreaseSum_apply (a : ℕ → ℕ → ℝ) (t : ℕ) :
    weightIncreaseSum a t = ∑ i ∈ Finset.Icc 1 t, max (a (t + 1) i - a t i) 0 := by rfl
theorem weightIncreaseSum_nonneg (a : ℕ → ℕ → ℝ) (t : ℕ) : 0 ≤ weightIncreaseSum a t :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

theorem sum_abs_weight_sub_eq {a : ℕ → ℕ → ℝ} (ha : IsSimplexWeight a) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i| =
      a (t + 1) (t + 1) + 2 * weightIncreaseSum a t := by
  have hsum1 := ha.sum_eq_one ht
  have hsum2 := ha.sum_eq_one (show 1 ≤ t + 1 by omega)
  rw [Icc_one_succ, Finset.sum_insert (by simp)] at hsum2
  have habs : ∀ x : ℝ, |x| = 2 * max x 0 - x := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ habs (a (t + 1) i - a t i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← weightIncreaseSum_apply, Finset.sum_sub_distrib, hsum1]
  linarith

theorem weightIncreaseSum_eq_zero_of_le {a : ℕ → ℕ → ℝ} {t : ℕ}
    (hle : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i ≤ a t i) :
    weightIncreaseSum a t = 0 := by
  rw [weightIncreaseSum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ max_eq_right (sub_nonpos.mpr (hle i hi))

theorem sum_abs_weight_sub_eq_of_le {a : ℕ → ℕ → ℝ} (ha : IsSimplexWeight a) {t : ℕ}
    (ht : 1 ≤ t) (hle : ∀ i ∈ Finset.Icc 1 t, a (t + 1) i ≤ a t i) :
    ∑ i ∈ Finset.Icc 1 t, |a (t + 1) i - a t i| = a (t + 1) (t + 1) := by
  rw [sum_abs_weight_sub_eq ha ht, weightIncreaseSum_eq_zero_of_le hle]; ring

theorem shrinkageWeights_succ_le {β : ℕ → ℝ} (hβ1 : β 1 = 1)
    (hβ : ∀ k, 2 ≤ k → 0 ≤ β k ∧ β k ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t, shrinkageWeights β (t + 1) i ≤ shrinkageWeights β t i := fun i hi ↦ by
  have hnn : 0 ≤ shrinkageWeights β t i := (isSimplexWeight_shrinkageWeights hβ1 hβ).nonneg hi
  have hb : 0 ≤ β (t + 1) := (hβ (t + 1) (by omega)).1
  rw [shrinkageWeights_succ_of_le β (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]; nlinarith

theorem kernelWeights_succ_le_of_antitone {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hg0 : 0 < g 0)
    (hant : Antitone g) {t : ℕ} (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t, kernelWeights g (t + 1) i ≤ kernelWeights g t i := fun i hi ↦ by
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
  rw [kernelWeights_of_le g hi1 (by omega), kernelWeights_of_le g hi1 hit]
  have hS_le : kernelSum g t ≤ kernelSum g (t + 1) := by
    rw [kernelSum_def, kernelSum_def, Finset.sum_range_succ]; linarith [hg t]
  exact div_le_div₀ (hg _) (hant (by omega)) (kernelSum_pos hg hg0 ht) hS_le

theorem uniformWeights_succ_le {t : ℕ} (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t, uniformWeights (t + 1) i ≤ uniformWeights t i := by
  rw [uniformWeights_def]
  exact kernelWeights_succ_le_of_antitone (fun _ ↦ zero_le_one) zero_lt_one (fun _ _ _ ↦ le_rfl) ht

theorem discountedWeights_succ_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t, discountedWeights γ (t + 1) i ≤ discountedWeights γ t i := by
  rw [discountedWeights_def]
  exact kernelWeights_succ_le_of_antitone (fun k ↦ pow_nonneg hγ0 k) (by simp)
    (fun _ _ hkl ↦ pow_le_pow_of_le_one hγ0 hγ1 hkl) ht

theorem windowedUniformWeights_succ_le {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t,
      windowedUniformWeights m (t + 1) i ≤ windowedUniformWeights m t i := by
  rw [windowedUniformWeights_def]
  refine kernelWeights_succ_le_of_antitone (fun k ↦ by split_ifs <;> positivity)
    (by simp [show 0 < m by omega]) (fun a b hab ↦ ?_) ht
  split_ifs <;> first | exact le_rfl | omega | exact zero_le_one

theorem windowedDiscountedWeights_succ_le {γ : ℝ} {m t : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ∀ i ∈ Finset.Icc 1 t,
      windowedDiscountedWeights γ m (t + 1) i ≤ windowedDiscountedWeights γ m t i := by
  rw [windowedDiscountedWeights_def]
  refine kernelWeights_succ_le_of_antitone (fun k ↦ by split_ifs <;> positivity)
    (by simp [show 0 < m by omega]) (fun a b hab ↦ ?_) ht
  split_ifs <;> first | exact pow_le_pow_of_le_one hγ0 hγ1 hab | omega | exact pow_nonneg hγ0 a |
    exact le_rfl

/-! ### Convergent linear recursion (Appendix Lemma 6) -/

private theorem linear_recursion_unroll {α : ℝ} {e δ : ℕ → ℝ}
    (hδ : ∀ t, δ (t + 1) = α * δ t + e t) (t : ℕ) :
    δ t = α ^ t * δ 0 + ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * e k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hδ t, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      pow_succ', mul_add, Finset.mul_sum]
    have hsum : ∑ x ∈ Finset.range t, α * (α ^ (t - 1 - x) * e x) =
        ∑ x ∈ Finset.range t, α ^ (t - x) * e x := Finset.sum_congr rfl fun k hk ↦ by
      have hsub : t - k = (t - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hsub, pow_succ']; ring
    rw [hsum]; ring

private theorem sum_pow_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {N t : ℕ} (hNt : N ≤ t) :
    ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) ≤ 1 / (1 - α) := by
  have hbij : ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) = ∑ j ∈ Finset.range (t - N), α ^ j := by
    refine Finset.sum_bij (fun k _ ↦ t - 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij, geom_sum_eq hα1.ne]
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  have h2 : (α ^ (t - N) - 1) / (α - 1) = (1 - α ^ (t - N)) / (1 - α) := by
    have : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne; field_simp; ring
  rw [h2]; exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0 (t - N)]) h1.le

theorem tendsto_linear_recursion {α bStar : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b x : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 bStar))
    (hx : ∀ t, x (t + 1) = α * x t + b t) :
    Tendsto x atTop (𝓝 (bStar / (1 - α))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let e : ℕ → ℝ := fun t ↦ b t - bStar
  let δ : ℕ → ℝ := fun t ↦ x t - bStar / (1 - α)
  have he0 : Tendsto e atTop (𝓝 0) := by simpa [e] using hb.sub_const bStar
  have hδ_rec : ∀ t, δ (t + 1) = α * δ t + e t := fun t ↦ by
    dsimp only [δ, e]; rw [hx t]; have : 1 - α ≠ 0 := h1α.ne'; field_simp; ring
  suffices hδ0 : Tendsto δ atTop (𝓝 0) by simpa [δ] using hδ0.add_const (bStar / (1 - α))
  obtain ⟨E, hE_bdd⟩ : ∃ E : ℝ, ∀ k, |e k| ≤ E := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto e he0).subset_closedBall 0
    exact ⟨max C 1, fun k ↦ (by simpa [Real.dist_eq] using hC ⟨k, rfl⟩ : |e k| ≤ C).trans
      (le_max_left _ _)⟩
  have hE_pos : 0 ≤ E := (abs_nonneg (e 0)).trans (hE_bdd 0)
  rw [Metric.tendsto_atTop] at he0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := he0 ((1 - α) * (ε / 2)) (by positivity)
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hterm1 : Tendsto (fun t : ℕ ↦ α ^ t * |δ 0|) atTop (𝓝 0) := by
    simpa using hpow0.mul_const |δ 0|
  have hterm2 : Tendsto (fun t : ℕ ↦ (E / (1 - α)) * α ^ (t - N)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℕ ↦ α ^ (t - N)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mp (by simpa using hpow0)
    simpa using hshift.const_mul (E / (1 - α))
  rw [Metric.tendsto_atTop] at hterm1 hterm2
  obtain ⟨τ₁, hτ₁⟩ := hterm1 (ε / 4) (by positivity)
  obtain ⟨τ₂, hτ₂⟩ := hterm2 (ε / 4) (by positivity)
  refine ⟨max N (max τ₁ τ₂), fun t ht ↦ ?_⟩
  have htN : N ≤ t := (le_max_left _ _).trans ht
  have ht1 : τ₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht2 : τ₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  rw [Real.dist_eq, sub_zero, linear_recursion_unroll hδ_rec t,
    ← Finset.sum_range_add_sum_Ico _ htN]
  have hhead : |∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k| ≤ (E / (1 - α)) * α ^ (t - N) := by
    calc |∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k|
        ≤ ∑ k ∈ Finset.range N, |α ^ (t - 1 - k) * e k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, α ^ (t - N) * E * α ^ (N - 1 - k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
          have hsub : t - 1 - k = (t - N) + (N - 1 - k) := by
            have := Finset.mem_range.mp hk; omega
          rw [hsub, pow_add]
          calc α ^ (t - N) * α ^ (N - 1 - k) * |e k|
              ≤ α ^ (t - N) * α ^ (N - 1 - k) * E :=
                mul_le_mul_of_nonneg_left (hE_bdd k) (by positivity)
            _ = α ^ (t - N) * E * α ^ (N - 1 - k) := by ring
      _ = α ^ (t - N) * E * ∑ k ∈ Finset.range N, α ^ (N - 1 - k) := by rw [Finset.mul_sum]
      _ ≤ α ^ (t - N) * E * (1 / (1 - α)) := by
          rw [← Nat.Ico_zero_eq_range]
          exact mul_le_mul_of_nonneg_left (sum_pow_sub_le hα0 hα1 (Nat.zero_le N))
            (by positivity)
      _ = (E / (1 - α)) * α ^ (t - N) := by ring
  have htail : |∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k| ≤ ε / 2 := by
    calc |∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k|
        ≤ ∑ k ∈ Finset.Ico N t, |α ^ (t - 1 - k) * e k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * ((1 - α) * (ε / 2)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
          have hek := hN k (Finset.mem_Ico.mp hk).1; rw [Real.dist_eq, sub_zero] at hek
          exact mul_le_mul_of_nonneg_left hek.le (pow_nonneg hα0 _)
      _ = (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k)) * ((1 - α) * (ε / 2)) := by
          rw [Finset.sum_mul]
      _ ≤ (1 / (1 - α)) * ((1 - α) * (ε / 2)) :=
          mul_le_mul_of_nonneg_right (sum_pow_sub_le hα0 hα1 htN) (by positivity)
      _ = ε / 2 := by field_simp
  have h1_lt : α ^ t * |δ 0| < ε / 4 := by
    have := hτ₁ t ht1; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have h2_lt : (E / (1 - α)) * α ^ (t - N) < ε / 4 := by
    have := hτ₂ t ht2; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have htri1 := abs_add_le (α ^ t * δ 0)
    (∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k + ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k)
  have htri2 := abs_add_le (∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k)
    (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 t)] at htri1; linarith

theorem tendsto_linear_recursion_eventually {α bStar : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b x : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 bStar))
    (hx : ∀ᶠ t in atTop, x (t + 1) = α * x t + b t) :
    Tendsto x atTop (𝓝 (bStar / (1 - α))) := by
  rw [eventually_atTop] at hx; obtain ⟨T, hT⟩ := hx
  rw [← tendsto_add_atTop_iff_nat T]
  exact tendsto_linear_recursion hα0 hα1 (hb.comp (tendsto_add_atTop_nat T)) fun t ↦ by
    simpa [Nat.add_right_comm, Nat.add_assoc] using hT (t + T) (Nat.le_add_left T t)

/-! ### Uniform and exponentially discounted drift summations -/

/-- Accumulated drift sum $S(t) = \sum_{i=1}^{t-1} \alpha^{t-i} / (i+1)$ under uniform weights. -/
noncomputable def uniformDriftSum (α : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) / ((i : ℝ) + 1)
theorem uniformDriftSum_def (α : ℝ) :
    uniformDriftSum α = fun t : ℕ ↦ ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) / ((i : ℝ) + 1) := by rfl
@[simp] theorem uniformDriftSum_apply (α : ℝ) (t : ℕ) :
    uniformDriftSum α t = ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) / ((i : ℝ) + 1) := by rfl

/-- Threshold index $t_0 = \lceil 2\alpha / (1 - \alpha) \rceil$ for the uniform $O(1/t)$ bound. -/
noncomputable def uniformThreshold (α : ℝ) : ℕ := Nat.ceil (2 * α / (1 - α))
theorem uniformThreshold_def (α : ℝ) : uniformThreshold α = Nat.ceil (2 * α / (1 - α)) := by rfl

/-- Numerator constant $A = \max\{t_0 S(t_0), 2\alpha / (1 - \alpha)\}$ for uniform weights. -/
noncomputable def uniformSumConst (α : ℝ) : ℝ :=
  max ((uniformThreshold α : ℝ) * uniformDriftSum α (uniformThreshold α)) (2 * α / (1 - α))
theorem uniformSumConst_def (α : ℝ) : uniformSumConst α =
    max ((uniformThreshold α : ℝ) * uniformDriftSum α (uniformThreshold α))
      (2 * α / (1 - α)) := by rfl

theorem uniformDriftSum_succ (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    uniformDriftSum α (t + 1) = α / ((t : ℝ) + 1) + α * uniformDriftSum α t := by
  rw [uniformDriftSum_apply, uniformDriftSum_apply, Finset.sum_Ico_succ_top ht,
    Nat.add_sub_cancel_left, pow_one, Finset.mul_sum, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsub : t + 1 - i = (t - i) + 1 := by have := (Finset.mem_Ico.mp hi).2; omega
  rw [hsub, pow_succ']; ring

theorem one_le_uniformThreshold {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ uniformThreshold α :=
  Nat.ceil_pos.mpr (div_pos (by positivity) (sub_pos.mpr hα1))

theorem uniformDriftSum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ}
    (ht : uniformThreshold α ≤ t) :
    uniformDriftSum α t ≤ uniformSumConst α / (t : ℝ) := by
  have ht0_pos : 1 ≤ uniformThreshold α := one_le_uniformThreshold hα0 hα1
  induction t, ht using Nat.le_induction with
  | base =>
    have hc : (0 : ℝ) < uniformThreshold α := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hc, mul_comm, uniformSumConst_def]; exact le_max_left _ _
  | succ t ht ih =>
    have ht1 : 1 ≤ t := ht0_pos.trans ht
    have htc : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht1c : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    push_cast; rw [uniformDriftSum_succ α ht1]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hα0.le)).trans ?_
    rw [le_div_iff₀ ht1c]
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hceil : 2 * α ≤ (t : ℝ) * (1 - α) :=
      (div_le_iff₀ h1α).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    have hA : 2 * α ≤ uniformSumConst α * (1 - α) := (div_le_iff₀ h1α).mp (le_max_right _ _)
    have hA_nn : 0 ≤ uniformSumConst α := le_trans (by positivity) (le_max_right _ _)
    have hrat : α / (t : ℝ) ≤ (1 - α) / 2 := by rw [div_le_div_iff₀ htc zero_lt_two]; linarith
    have hmul := mul_le_mul_of_nonneg_left hrat hA_nn
    have hexp : (α / ((t : ℝ) + 1) + α * (uniformSumConst α / (t : ℝ))) * ((t : ℝ) + 1) =
        α + α * uniformSumConst α + uniformSumConst α * (α / (t : ℝ)) := by
      have : (t : ℝ) ≠ 0 := htc.ne'; have : (t : ℝ) + 1 ≠ 0 := ht1c.ne'; field_simp; ring
    rw [hexp]; linarith

theorem tendsto_uniformDriftSum {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (uniformDriftSum α) atTop (𝓝 0) := by
  have hb : Tendsto (fun t : ℕ ↦ α / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℕ ↦ (((t : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hinv.const_mul α
  have hrec : ∀ᶠ t in atTop,
      uniformDriftSum α (t + 1) = α * uniformDriftSum α t + α / ((t : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with t ht; rw [uniformDriftSum_succ α ht, add_comm]
  simpa using tendsto_linear_recursion_eventually hα0 hα1 hb hrec

/-- Accumulated drift sum
$S_\gamma(t) = \sum_{i=1}^{t-1} (1-\gamma)\alpha^{t-i}/(1-\gamma^{i+1})$. -/
noncomputable def discountedDriftSum (α γ : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 t, (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1))
theorem discountedDriftSum_def (α γ : ℝ) : discountedDriftSum α γ =
    fun t : ℕ ↦ ∑ i ∈ Finset.Ico 1 t, (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1)) := by rfl
@[simp] theorem discountedDriftSum_apply (α γ : ℝ) (t : ℕ) :
    discountedDriftSum α γ t =
      ∑ i ∈ Finset.Ico 1 t, (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1)) := by rfl

/-- Threshold index $t_0$ for the exponentially discounted tracking-error bound. -/
noncomputable def discountedThreshold (α γ : ℝ) : ℕ :=
  Nat.ceil (Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ)
theorem discountedThreshold_def (α γ : ℝ) : discountedThreshold α γ =
    Nat.ceil (Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ) := by rfl

/-- Constant $A_\gamma$ for the exponentially discounted tracking-error bound. -/
noncomputable def discountedSumConst (α γ : ℝ) : ℝ :=
  max ((1 - γ ^ discountedThreshold α γ) *
      discountedDriftSum α γ (discountedThreshold α γ) / (1 - γ))
    (2 * α / (1 - α))
theorem discountedSumConst_def (α γ : ℝ) : discountedSumConst α γ =
    max ((1 - γ ^ discountedThreshold α γ) *
        discountedDriftSum α γ (discountedThreshold α γ) / (1 - γ))
      (2 * α / (1 - α)) := by rfl

theorem discountedDriftSum_succ (α γ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    discountedDriftSum α γ (t + 1) =
      (1 - γ) * α / (1 - γ ^ (t + 1)) + α * discountedDriftSum α γ t := by
  rw [discountedDriftSum_apply, discountedDriftSum_apply, Finset.sum_Ico_succ_top ht,
    Nat.add_sub_cancel_left, pow_one, Finset.mul_sum, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsub : t + 1 - i = (t - i) + 1 := by have := (Finset.mem_Ico.mp hi).2; omega
  rw [hsub, pow_succ']; ring

theorem one_le_discountedThreshold {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 ≤ discountedThreshold α γ := by
  rw [discountedThreshold_def]
  have hden : 1 - α < 1 + α - 2 * γ * α := by nlinarith
  have hnum_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hden_pos : 0 < 1 + α - 2 * γ * α := hnum_pos.trans hden
  exact Nat.ceil_pos.mpr (div_pos_of_neg_of_neg
    (Real.log_neg (div_pos hnum_pos hden_pos) ((div_lt_one hden_pos).mpr hden))
    (Real.log_neg hγ0 hγ1))

theorem discountedDriftSum_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {t : ℕ} (ht : discountedThreshold α γ ≤ t) :
    discountedDriftSum α γ t ≤ discountedSumConst α γ * (1 - γ) / (1 - γ ^ t) := by
  have ht0_pos : 1 ≤ discountedThreshold α γ := one_le_discountedThreshold hα0 hα1 hγ0 hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  induction t, ht using Nat.le_induction with
  | base =>
    have hgt0 : 0 < 1 - γ ^ discountedThreshold α γ :=
      sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
    rw [le_div_iff₀ hgt0, discountedSumConst_def]
    have hmax := le_max_left ((1 - γ ^ discountedThreshold α γ) *
      discountedDriftSum α γ (discountedThreshold α γ) / (1 - γ)) (2 * α / (1 - α))
    rw [div_le_iff₀ h1γ] at hmax; linarith
  | succ t ht ih =>
    have ht1 : 1 ≤ t := ht0_pos.trans ht
    have hgt : 0 < 1 - γ ^ t := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
    have hgt1 : 0 < 1 - γ ^ (t + 1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
    rw [discountedDriftSum_succ α γ ht1]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hα0.le)).trans ?_
    rw [le_div_iff₀ hgt1]
    let r₀ : ℝ := (1 - α) / (1 + α - 2 * γ * α)
    have hnum_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hden_pos : 0 < 1 + α - 2 * γ * α := by nlinarith
    have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
    have hceil : Real.log r₀ / Real.log γ ≤ (t : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
    have hmul_log : (t : ℝ) * Real.log γ ≤ Real.log r₀ := by
      have := mul_le_mul_of_nonpos_right hceil hlogγ.le; rwa [div_mul_cancel₀ _ hlogγ.ne] at this
    have hpow_le : γ ^ t ≤ r₀ := by
      have hexp := Real.exp_le_exp.mpr hmul_log
      rwa [Real.exp_nat_mul, Real.exp_log hγ0, Real.exp_log (div_pos hnum_pos hden_pos)] at hexp
    have hrat_le : γ ^ t * (1 - γ) / (1 - γ ^ t) ≤ (1 - α) / (2 * α) := by
      rw [div_le_div_iff₀ hgt (by positivity)]; rw [le_div_iff₀ hden_pos] at hpow_le; nlinarith
    have hstep : α * (γ ^ t * (1 - γ) / (1 - γ ^ t)) ≤ (1 - α) / 2 := by
      have := mul_le_mul_of_nonneg_left hrat_le hα0.le
      have hα_ne : α ≠ 0 := hα0.ne'
      exact this.trans_eq (by field_simp)
    have hA : 2 * α ≤ discountedSumConst α γ * (1 - α) :=
      (div_le_iff₀ hnum_pos).mp (le_max_right _ _)
    have hA_nn : 0 ≤ discountedSumConst α γ := le_trans (by positivity) (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hstep hA_nn
    have hsplit : 1 - γ ^ (t + 1) = (1 - γ ^ t) + γ ^ t * (1 - γ) := by rw [pow_succ]; ring
    have hexp : ((1 - γ) * α / (1 - γ ^ (t + 1)) +
        α * (discountedSumConst α γ * (1 - γ) / (1 - γ ^ t))) * (1 - γ ^ (t + 1)) =
        (α + α * discountedSumConst α γ +
          discountedSumConst α γ * (α * (γ ^ t * (1 - γ) / (1 - γ ^ t)))) * (1 - γ) := by
      rw [add_mul, div_mul_cancel₀ _ hgt1.ne', mul_assoc, hsplit, mul_add]
      have hdiv : (discountedSumConst α γ * (1 - γ) / (1 - γ ^ t)) * (1 - γ ^ t) =
          discountedSumConst α γ * (1 - γ) := div_mul_cancel₀ _ hgt.ne'
      rw [hdiv]; ring
    rw [hexp]; exact mul_le_mul_of_nonneg_right (by linarith) h1γ.le

theorem tendsto_discountedDriftSum {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (discountedDriftSum α γ) atTop (𝓝 ((1 - γ) * α / (1 - α))) := by
  have hb : Tendsto (fun t : ℕ ↦ (1 - γ) * α / (1 - γ ^ (t + 1))) atTop (𝓝 ((1 - γ) * α)) := by
    have hpow : Tendsto (fun t : ℕ ↦ γ ^ (t + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp (tendsto_add_atTop_nat 1)
    have hden : Tendsto (fun t : ℕ ↦ 1 - γ ^ (t + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 - γ) * α)).div hden one_ne_zero
  have hrec : ∀ᶠ t in atTop, discountedDriftSum α γ (t + 1) =
      α * discountedDriftSum α γ t + (1 - γ) * α / (1 - γ ^ (t + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with t ht; rw [discountedDriftSum_succ α γ ht, add_comm]
  exact tendsto_linear_recursion_eventually hα0 hα1 hb hrec

/-! ### Windowed geometric sum, asymptotic limits, and finite-time cutoff inequalities -/

theorem sum_pow_Ico_sub {α : ℝ} (hα : α ≠ 1) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) = α * (1 - α ^ (t - 1)) / (1 - α) := by
  have hbij : ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) = ∑ j ∈ Finset.range (t - 1), α * α ^ j := by
    refine Finset.sum_bij (fun i _ ↦ t - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; have hsub : t - i = (t - 1 - i) + 1 := by have := (Finset.mem_Ico.mp hi).2; omega
      rw [hsub, pow_succ']
  rw [hbij, ← Finset.mul_sum, geom_sum_eq hα]
  have : α - 1 ≠ 0 := sub_ne_zero.mpr hα; have : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp; ring

theorem tendsto_windowedDiscounted_factor_atTop {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun m : ℕ ↦ (1 - γ) / (1 - γ ^ m)) atTop (𝓝 (1 - γ)) := by
  have hden : Tendsto (fun m : ℕ ↦ 1 - γ ^ m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1)
  simpa [Pi.div_def] using (tendsto_const_nhds (x := 1 - γ)).div hden one_ne_zero

theorem tendsto_windowedDiscounted_factor_nhdsWithin_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) / (1 - γ ^ m)) (𝓝[<] 1) (𝓝 (1 / (m : ℝ))) := by
  have hsum : ∀ n : ℕ, Tendsto (fun γ : ℝ ↦ ∑ k ∈ Finset.range n, γ ^ k) (𝓝 1) (𝓝 (n : ℝ)) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      exact ih.add (by simpa using (continuous_pow k).continuousAt.tendsto (x := (1 : ℝ)))
  have hlim : Tendsto (fun γ : ℝ ↦ 1 / ∑ k ∈ Finset.range m, γ ^ k) (𝓝[<] 1)
      (𝓝 (1 / (m : ℝ))) :=
    (tendsto_const_nhds.div (hsum m) (Nat.cast_ne_zero.mpr (by omega))).mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ ⟨hγ0, hγ1⟩
  have hne : γ ≠ 1 := hγ1.ne
  have : γ - 1 ≠ 0 := sub_ne_zero.mpr hne; have : 1 - γ ≠ 0 := sub_ne_zero.mpr hne.symm
  have : γ ^ m - 1 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)).ne
  have : 1 - γ ^ m ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)).ne'
  rw [geom_sum_eq hne]; field_simp; ring

private theorem one_add_pow_ge_quad {y : ℝ} (hy : 0 ≤ y) (L : ℕ) :
    1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2 ≤ (1 + y) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + y)
    have hL : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) := by
      rcases L with _ | L; · simp
      · have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
        push_cast at this ⊢; nlinarith
    have hextra : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 3 :=
      mul_nonneg (div_nonneg hL zero_le_two) (pow_nonneg hy 3)
    have hpoly : (1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2) * (1 + y) =
        1 + ((L : ℝ) + 1) * y + ((L : ℝ) + 1) * (L : ℝ) / 2 * y ^ 2 +
          (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 3 := by ring
    push_cast
    have hrhs : 1 + ((L : ℝ) + 1) * y + ((L : ℝ) + 1) * ((L : ℝ) + 1 - 1) / 2 * y ^ 2 ≤
        (1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2) * (1 + y) := by
      rw [hpoly, add_sub_cancel_right]; linarith
    exact hrhs.trans hmul

private theorem one_sub_pow_ge_linear {x : ℝ} (hx1 : x ≤ 1) (L : ℕ) :
    1 - (L : ℝ) * x ≤ (1 - x) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have hsq : 0 ≤ (L : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg L) (sq_nonneg x)
    push_cast; nlinarith

private theorem sum_range_mul_pow_succ {α : ℝ} (hα : α ≠ 1) (L : ℕ) :
    ∑ j ∈ Finset.range L, (j : ℝ) * α ^ (j + 1) =
      (α ^ 2 - (L : ℝ) * α ^ (L + 1) + ((L : ℝ) - 1) * α ^ (L + 2)) / (1 - α) ^ 2 := by
  have : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

private theorem single_crossing_sum_nonneg {m : ℕ} {α α₀ : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ α₀)
    (hα₀_pos : 0 < α₀)
    (hsum0 : 0 ≤ ∑ i ∈ Finset.Ico 1 m, (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α₀ ^ (m - i)) :
    0 ≤ ∑ i ∈ Finset.Ico 1 m, (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α ^ (m - i) := by
  let r : ℝ := α / α₀
  have hr0 : 0 ≤ r := div_nonneg hα0 hα₀_pos.le
  have hr1 : r ≤ 1 := (div_le_one hα₀_pos).mpr hα_le
  let i₀ : ℕ := m / 2
  have hterm : ∀ i ∈ Finset.Ico 1 m,
      (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α₀ ^ (m - i) * r ^ (m - i₀) ≤
        (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α ^ (m - i) := fun i hi ↦ by
    have hα_eq : α ^ (m - i) = α₀ ^ (m - i) * r ^ (m - i) := by
      rw [← mul_pow, mul_div_cancel₀ _ hα₀_pos.ne']
    rw [hα_eq, ← mul_assoc]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hi).2; omega)
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    by_cases hcmp : i < i₀
    · have hc_neg : (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α₀ ^ (m - i) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_div_iff₀ hm_pos hi_pos).mpr
          (by linarith [show (2 : ℝ) * ((i : ℝ) + 1) ≤ m by exact_mod_cast (by omega)])))
          (pow_nonneg hα₀_pos.le _)
      exact mul_le_mul_of_nonpos_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) hc_neg
    · have hc_pos : 0 ≤ (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α₀ ^ (m - i) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hi_pos hm_pos).mpr
          (by linarith [show (m : ℝ) ≤ 2 * ((i : ℝ) + 1) by exact_mod_cast (by omega)])))
          (pow_nonneg hα₀_pos.le _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) hc_pos
  exact (mul_nonneg hsum0 (pow_nonneg hr0 _)).trans
    ((Finset.sum_mul _ _ _).trans_le (Finset.sum_le_sum hterm))

private theorem small_window_k1_le {m : ℕ} (hm2 : 2 ≤ m) (hm13 : m ≤ 13) {α : ℝ}
    (hα0 : 0 ≤ α) (hrhs : (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) < 1) :
    ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) / ((i : ℝ) + 1) ≤
      (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) := by
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]; norm_num; linarith
  · have hα_le : α ≤ 91 / 100 := by
      by_contra! hgt
      have hmono : (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, (91 / 100 : ℝ) ^ (m - i) ≤
          (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by norm_num) hgt.le _) (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, (91 / 100 : ℝ) ^ (m - i) := by
        interval_cases m <;> norm_num [Finset.sum_Ico_succ_top]
      linarith
    have hdiff0 : 0 ≤ ∑ i ∈ Finset.Ico 1 m,
        (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * (91 / 100 : ℝ) ^ (m - i) := by
      interval_cases m <;> norm_num [Finset.sum_Ico_succ_top]
    have hsc := single_crossing_sum_nonneg hα0 hα_le (by norm_num) hdiff0
    have hrew : ∑ i ∈ Finset.Ico 1 m, (2 / (m : ℝ) - 1 / ((i : ℝ) + 1)) * α ^ (m - i) =
        (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) -
          ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) / ((i : ℝ) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

private theorem poly_even_nonneg {L x : ℝ} (hL : 7 ≤ L) (hx : 0 ≤ x) :
    0 ≤ L ^ 5 * x ^ 3 - L ^ 4 * x ^ 2 - 3 * L ^ 3 * x ^ 3 + 2 * L ^ 3 * x ^ 2 -
      2 * L ^ 2 * x ^ 3 + 9 * L ^ 2 * x ^ 2 - 8 * L ^ 2 * x + 2 * L ^ 2 -
      4 * L * x ^ 3 + 6 * L * x ^ 2 - 2 * L + 8 * x ^ 3 - 24 * x ^ 2 + 24 * x - 8 := by
  let n : ℝ := L - 7; let z : ℝ := L * x
  have hn : 0 ≤ n := sub_nonneg.mpr hL; have hz : 0 ≤ z := mul_nonneg (by linarith) hx
  refine nonneg_of_mul_nonneg_right ?_ (show 0 < L ^ 3 by positivity)
  have hid : L ^ 3 * (L ^ 5 * x ^ 3 - L ^ 4 * x ^ 2 - 3 * L ^ 3 * x ^ 3 + 2 * L ^ 3 * x ^ 2 -
      2 * L ^ 2 * x ^ 3 + 9 * L ^ 2 * x ^ 2 - 8 * L ^ 2 * x + 2 * L ^ 2 -
      4 * L * x ^ 3 + 6 * L * x ^ 2 - 2 * L + 8 * x ^ 3 - 24 * x ^ 2 + 24 * x - 8) =
      (n ^ 5 + 35 * n ^ 4 + 487 * n ^ 3 + 3365 * n ^ 2 + 11532 * n + 15660) * z * (z - 1) ^ 2 +
      (n ^ 5 + 59 / 2 * n ^ 4 + 693 / 2 * n ^ 3 + 4141 / 2 * n ^ 2 + 12907 / 2 * n + 8573) *
        (z - 1 / 2) ^ 2 +
      (15 / 2 * n ^ 4 + 405 / 2 * n ^ 3 + 4025 / 2 * n ^ 2 + 17465 / 2 * n + 13955) *
        (z - 9 / 10) ^ 2 +
      (7 / 4 * n ^ 5 + 1091 / 20 * n ^ 4 + 13307 / 20 * n ^ 3 + 15825 / 4 * n ^ 2 +
        114033 / 10 * n + 63106 / 5) := by dsimp only [n, z]; ring
  rw [hid]; positivity

private theorem poly_odd_nonneg {L x : ℝ} (hL : 7 ≤ L) (hx : 0 ≤ x) :
    0 ≤ L ^ 5 * x ^ 3 + L ^ 4 * x ^ 3 - L ^ 4 * x ^ 2 - 3 * L ^ 3 * x ^ 3 -
      L ^ 2 * x ^ 3 + 11 * L ^ 2 * x ^ 2 - 10 * L ^ 2 * x + 2 * L ^ 2 -
      22 * L * x ^ 3 + 38 * L * x ^ 2 - 14 * L * x - 2 * L +
      24 * x ^ 3 - 72 * x ^ 2 + 72 * x - 24 := by
  let n : ℝ := L - 7; let z : ℝ := L * x
  have hn : 0 ≤ n := sub_nonneg.mpr hL; have hz : 0 ≤ z := mul_nonneg (by linarith) hx
  refine nonneg_of_mul_nonneg_right ?_ (show 0 < L ^ 3 by positivity)
  have hid : L ^ 3 * (L ^ 5 * x ^ 3 + L ^ 4 * x ^ 3 - L ^ 4 * x ^ 2 - 3 * L ^ 3 * x ^ 3 -
      L ^ 2 * x ^ 3 + 11 * L ^ 2 * x ^ 2 - 10 * L ^ 2 * x + 2 * L ^ 2 -
      22 * L * x ^ 3 + 38 * L * x ^ 2 - 14 * L * x - 2 * L +
      24 * x ^ 3 - 72 * x ^ 2 + 72 * x - 24) =
      (n ^ 5 + 36 * n ^ 4 + 515 * n ^ 3 + 3660 * n ^ 2 + 12900 * n + 18000) * z * (z - 1) ^ 2 +
      (n ^ 5 + 103 / 4 * n ^ 4 + 457 / 2 * n ^ 3 + 3321 / 4 * n ^ 2 + 2249 / 2 * n + 624) *
        (z - 1 / 2) ^ 2 +
      (45 / 4 * n ^ 4 + 645 / 2 * n ^ 3 + 13315 / 4 * n ^ 2 + 29495 / 2 * n + 23700) *
        (z - 9 / 10) ^ 2 +
      (7 / 4 * n ^ 5 + 1049 / 20 * n ^ 4 + 11633 / 20 * n ^ 3 + 57283 / 20 * n ^ 2 +
        27557 / 5 * n + 1227) := by dsimp only [n, z]; ring
  rw [hid]; positivity

private theorem quadratic_nonpos_of_endpoints {A B C u u₁ u₂ : ℝ} (hA : 0 ≤ A)
    (hu₁ : u₁ ≤ u) (hu₂ : u ≤ u₂) (hf₁ : A * u₁ ^ 2 + B * u₁ + C ≤ 0)
    (hf₂ : A * u₂ ^ 2 + B * u₂ + C ≤ 0) :
    A * u ^ 2 + B * u + C ≤ 0 := by
  rcases eq_or_lt_of_le (hu₁.trans hu₂) with h_eq | h_lt
  · rwa [show u = u₁ by linarith]
  · refine nonpos_of_mul_nonpos_right ?_ (sub_pos.mpr h_lt)
    have hid : (u₂ - u₁) * (A * u ^ 2 + B * u + C) =
        (u₂ - u) * (A * u₁ ^ 2 + B * u₁ + C) + (u - u₁) * (A * u₂ ^ 2 + B * u₂ + C) -
          A * (u₂ - u) * (u - u₁) * (u₂ - u₁) := by ring
    rw [hid]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ u₂ - u) hf₁
    have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ u - u₁) hf₂
    have h3 : 0 ≤ A * (u₂ - u) * (u - u₁) * (u₂ - u₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)) (by linarith)
    linarith

private theorem cutoff_L2x_gt_two {L m x : ℝ} (hL7 : 7 ≤ L) (hm_lo : 2 * L ≤ m)
    (hm_hi : m ≤ 2 * L + 1) (hx_pos : 0 < x)
    (hlt : 2 * ((1 - x) * (m - 1)) < m * ((1 - x) + (m - 1) * x)) :
    2 < L ^ 2 * x := by
  have hid : m * ((1 - x) + (m - 1) * x) - 2 * ((1 - x) * (m - 1)) =
      (m ^ 2 - 2) * x - (m - 2) := by ring
  have h1 : m - 2 < (m ^ 2 - 2) * x := by linarith
  have hm2 : m ^ 2 - 2 ≤ 5 * L ^ 2 := by nlinarith
  have h2 : (m ^ 2 - 2) * x ≤ 5 * (L ^ 2 * x) := by
    have := mul_le_mul_of_nonneg_right hm2 hx_pos.le; linarith
  linarith

private theorem cutoff_quad_nonpos {L k m x u : ℝ} (hL7 : 7 ≤ L) (hL2x : 2 < L ^ 2 * x)
    (hx_pos : 0 < x) (hx1 : x < 1)
    (hpar : (m = 2 * L ∧ k = L) ∨ (m = 2 * L + 1 ∧ k = L + 1))
    (hu_lo : max 0 (1 - L * x) ≤ u)
    (hu_hi : u ≤ 2 * (1 - x) ^ 2 /
      (2 * (1 - x) ^ 2 + 2 * L * x * (1 - x) + L * (L - 1) * x ^ 2)) :
    2 * (k + 1) * x * u ^ 2 +
      (m * (k + 1) * x ^ 2 - (k + 1) * x * (1 - x) - (1 - x) * (1 + (L - 1) * x)) * u +
      ((1 - x) ^ 2 - (k + 1) * x * (1 - x)) ≤ 0 := by
  have hk_ge : L ≤ k := by rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith
  have hk0 : 0 ≤ k := by linarith
  have hD_pos : 0 < 2 * (1 - x) ^ 2 + 2 * L * x * (1 - x) + L * (L - 1) * x ^ 2 := by
    have : 0 ≤ L * (L - 1) * x ^ 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (sq_nonneg x)
    have : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith)
    have : 0 ≤ 2 * L * x * (1 - x) := by positivity
    linarith
  refine quadratic_nonpos_of_endpoints (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hx_pos.le)
    hu_lo hu_hi ?_ ?_
  · by_cases hLx : L * x < 1
    · rw [max_eq_right (by linarith : 0 ≤ 1 - L * x)]
      rcases hpar with ⟨hm_eq, hk_eq⟩ | ⟨hm_eq, hk_eq⟩
      · rw [hm_eq, hk_eq]
        have hid : 2 * (L + 1) * x * (1 - L * x) ^ 2 +
            (2 * L * (L + 1) * x ^ 2 - (L + 1) * x * (1 - x) - (1 - x) * (1 + (L - 1) * x)) *
              (1 - L * x) + ((1 - x) ^ 2 - (L + 1) * x * (1 - x)) =
            -2 * x ^ 2 * (L ^ 2 * x - 1) := by ring
        rw [hid]; nlinarith [sq_nonneg x]
      · rw [hm_eq, hk_eq]
        have hid : 2 * (L + 1 + 1) * x * (1 - L * x) ^ 2 +
            ((2 * L + 1) * (L + 1 + 1) * x ^ 2 - (L + 1 + 1) * x * (1 - x) -
              (1 - x) * (1 + (L - 1) * x)) * (1 - L * x) +
            ((1 - x) ^ 2 - (L + 1 + 1) * x * (1 - x)) =
            -3 * x ^ 2 * (L ^ 2 * x + L * x - 2) := by ring
        have hpos_Lx : 0 ≤ L * x := mul_nonneg (by linarith) hx_pos.le
        rw [hid]; nlinarith [sq_nonneg x]
    · push Not at hLx; rw [max_eq_left (by linarith : 1 - L * x ≤ 0)]
      have hid : 2 * (k + 1) * x * 0 ^ 2 +
          (m * (k + 1) * x ^ 2 - (k + 1) * x * (1 - x) - (1 - x) * (1 + (L - 1) * x)) * 0 +
          ((1 - x) ^ 2 - (k + 1) * x * (1 - x)) = -(1 - x) * ((k + 2) * x - 1) := by ring
      rw [hid]
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
      have hkx : 1 ≤ (k + 2) * x := by
        calc (1 : ℝ) ≤ L * x := hLx
          _ ≤ k * x := mul_le_mul_of_nonneg_right hk_ge hx_pos.le
          _ ≤ (k + 2) * x := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hkx)
  · refine nonpos_of_mul_nonpos_left ?_ (pow_pos hD_pos 2)
    let D : ℝ := 2 * (1 - x) ^ 2 + 2 * L * x * (1 - x) + L * (L - 1) * x ^ 2
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hfrac : ∀ A B C : ℝ,
        (A * (2 * (1 - x) ^ 2 / D) ^ 2 + B * (2 * (1 - x) ^ 2 / D) + C) * D ^ 2 =
          A * (2 * (1 - x) ^ 2) ^ 2 + B * (2 * (1 - x) ^ 2) * D + C * D ^ 2 := fun A B C ↦ by
      field_simp [hD_ne]
    rcases hpar with ⟨hm_eq, hk_eq⟩ | ⟨hm_eq, hk_eq⟩
    · rw [hm_eq, hk_eq]
      change (2 * (L + 1) * x * (2 * (1 - x) ^ 2 / D) ^ 2 +
          (2 * L * (L + 1) * x ^ 2 - (L + 1) * x * (1 - x) - (1 - x) * (1 + (L - 1) * x)) *
            (2 * (1 - x) ^ 2 / D) + ((1 - x) ^ 2 - (L + 1) * x * (1 - x))) * D ^ 2 ≤ 0
      rw [hfrac]
      have hid : 2 * (L + 1) * x * (2 * (1 - x) ^ 2) ^ 2 +
          (2 * L * (L + 1) * x ^ 2 - (L + 1) * x * (1 - x) - (1 - x) * (1 + (L - 1) * x)) *
            (2 * (1 - x) ^ 2) * D + ((1 - x) ^ 2 - (L + 1) * x * (1 - x)) * D ^ 2 =
          -((1 - x) * x ^ 2) * (L ^ 5 * x ^ 3 - L ^ 4 * x ^ 2 - 3 * L ^ 3 * x ^ 3 +
            2 * L ^ 3 * x ^ 2 - 2 * L ^ 2 * x ^ 3 + 9 * L ^ 2 * x ^ 2 - 8 * L ^ 2 * x +
            2 * L ^ 2 - 4 * L * x ^ 3 + 6 * L * x ^ 2 - 2 * L + 8 * x ^ 3 - 24 * x ^ 2 +
            24 * x - 8) := by dsimp only [D]; ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x])
        (poly_even_nonneg hL7 hx_pos.le)
    · rw [hm_eq, hk_eq]
      change (2 * (L + 1 + 1) * x * (2 * (1 - x) ^ 2 / D) ^ 2 +
          ((2 * L + 1) * (L + 1 + 1) * x ^ 2 - (L + 1 + 1) * x * (1 - x) -
            (1 - x) * (1 + (L - 1) * x)) * (2 * (1 - x) ^ 2 / D) +
          ((1 - x) ^ 2 - (L + 1 + 1) * x * (1 - x))) * D ^ 2 ≤ 0
      rw [hfrac]
      have hid : 2 * (L + 1 + 1) * x * (2 * (1 - x) ^ 2) ^ 2 +
          ((2 * L + 1) * (L + 1 + 1) * x ^ 2 - (L + 1 + 1) * x * (1 - x) -
            (1 - x) * (1 + (L - 1) * x)) * (2 * (1 - x) ^ 2) * D +
          ((1 - x) ^ 2 - (L + 1 + 1) * x * (1 - x)) * D ^ 2 =
          -((1 - x) * x ^ 2) * (L ^ 5 * x ^ 3 + L ^ 4 * x ^ 3 - L ^ 4 * x ^ 2 -
            3 * L ^ 3 * x ^ 3 - L ^ 2 * x ^ 3 + 11 * L ^ 2 * x ^ 2 - 10 * L ^ 2 * x +
            2 * L ^ 2 - 22 * L * x ^ 3 + 38 * L * x ^ 2 - 14 * L * x - 2 * L +
            24 * x ^ 3 - 72 * x ^ 2 + 72 * x - 24) := by dsimp only [D]; ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x])
        (poly_odd_nonneg hL7 hx_pos.le)

theorem exists_windowedUniform_cutoff {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ k ∈ Finset.Icc 1 m,
      (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
          ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) ≤
        (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp⟩
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have h0 : ∑ i ∈ Finset.Ico 1 m, (0 : ℝ) ^ (m - i) / ((i : ℝ) + 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [zero_pow (by have := (Finset.mem_Ico.mp hi).2; omega), zero_div]
    have h1 : ∑ i ∈ Finset.Ico 1 m, (0 : ℝ) ^ (m - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ zero_pow (by have := (Finset.mem_Ico.mp hi).2; omega)
    simp [h0, h1]
  by_cases hrhs1 : 1 ≤ (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i)
  · exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa [show m ≠ 1 by omega] using hrhs1⟩
  push Not at hrhs1
  by_cases hm13 : m ≤ 13
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      by simpa using small_window_k1_le hm2 hm13 hα0 hrhs1⟩
  push Not at hm13
  let k : ℕ := (m + 1) / 2; let L : ℕ := m - k
  refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  simp only [show k ≠ 1 by omega, ↓reduceIte]
  let x : ℝ := 1 - α
  have hx_pos : 0 < x := sub_pos.mpr hα1
  have hmc_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have htail_le : ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) ≤
      (α * (1 - α ^ L) / x) / (m : ℝ) +
        ((α ^ 2 - α * α ^ L * (1 + ((L : ℝ) - 1) * x)) / x ^ 2) / ((m : ℝ) * ((k : ℝ) + 1)) := by
    have hsec : ∀ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) ≤
        α ^ (m - i) / (m : ℝ) +
          (((m : ℝ) - 1 - i) * α ^ (m - i)) / ((m : ℝ) * ((k : ℝ) + 1)) := fun i hi ↦ by
      rcases Finset.mem_Ico.mp hi with ⟨hki, him⟩
      have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hid : (1 : ℝ) / ((i : ℝ) + 1) =
          1 / (m : ℝ) + ((m : ℝ) - 1 - i) / ((m : ℝ) * ((i : ℝ) + 1)) := by field_simp; ring
      rw [div_eq_mul_one_div, hid, mul_add, ← div_eq_mul_one_div]
      have hterm : α ^ (m - i) * (((m : ℝ) - 1 - i) / ((m : ℝ) * ((i : ℝ) + 1))) ≤
          (((m : ℝ) - 1 - i) * α ^ (m - i)) / ((m : ℝ) * ((k : ℝ) + 1)) := by
        rw [mul_div_assoc', mul_comm (α ^ (m - i))]
        refine div_le_div_of_nonneg_left (mul_nonneg ?_ (pow_nonneg hα0 _))
          (mul_pos hmc_pos hk1_pos) (mul_le_mul_of_nonneg_left ?_ hmc_pos.le)
        · linarith [show (i : ℝ) + 1 ≤ m by exact_mod_cast him]
        · linarith [show (k : ℝ) ≤ i by exact_mod_cast hki]
      linarith
    have hs0 : ∑ i ∈ Finset.Ico k m, α ^ (m - i) = α * (1 - α ^ L) / x := by
      have hbij : ∑ i ∈ Finset.Ico k m, α ^ (m - i) = ∑ j ∈ Finset.range L, α * α ^ j := by
        refine Finset.sum_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range, L] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; simp only [Finset.mem_range, L] at hj
          exact ⟨m - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hsub : m - i = (m - 1 - i) + 1 := by have := (Finset.mem_Ico.mp hi).2; omega
          rw [hsub, pow_succ']
      rw [hbij, ← Finset.mul_sum, geom_sum_eq hα1.ne]
      have : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne; have : x ≠ 0 := hx_pos.ne'
      dsimp only [x]; field_simp; ring
    have hs1 : ∑ i ∈ Finset.Ico k m, ((m : ℝ) - 1 - i) * α ^ (m - i) =
        (α ^ 2 - α * α ^ L * (1 + ((L : ℝ) - 1) * x)) / x ^ 2 := by
      have hbij : ∑ i ∈ Finset.Ico k m, ((m : ℝ) - 1 - i) * α ^ (m - i) =
          ∑ j ∈ Finset.range L, (j : ℝ) * α ^ (j + 1) := by
        refine Finset.sum_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range, L] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; simp only [Finset.mem_range, L] at hj
          exact ⟨m - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have him : i + 1 ≤ m := (Finset.mem_Ico.mp hi).2
          have hsub : m - i = (m - 1 - i) + 1 := by omega
          have hcast : ((m - 1 - i : ℕ) : ℝ) = (m : ℝ) - 1 - i := by
            rw [Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub, hcast]
      rw [hbij, sum_range_mul_pow_succ hα1.ne L]; dsimp only [x]
      have : 1 - α ≠ 0 := hx_pos.ne'; rw [pow_succ, pow_succ, pow_succ]; field_simp; ring
    refine (Finset.sum_le_sum hsec).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hs0, hs1]
  have hrhs_ge : 2 * (α - (α ^ L) ^ 2) / ((m : ℝ) * x) ≤
      (2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) := by
    rw [sum_pow_Ico_sub hα1.ne hm]
    have hpow_le : α * α ^ (m - 1) ≤ (α ^ L) ^ 2 := by
      rw [← pow_succ', Nat.sub_add_cancel hm, ← pow_mul]
      exact pow_le_pow_of_le_one hα0 hα1.le (by omega)
    have hnum : α - (α ^ L) ^ 2 ≤ α * (1 - α ^ (m - 1)) := by linarith
    dsimp only [x]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two)
      (by positivity)).trans_eq ?_
    have : (m : ℝ) ≠ 0 := hmc_pos.ne'; have : 1 - α ≠ 0 := hx_pos.ne'; field_simp
  let y : ℝ := x / α
  have hy_pos : 0 < y := div_pos hx_pos hα_pos
  have h1y : 1 + y = 1 / α := by dsimp only [y, x]; field_simp; ring
  have hL7 : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 7 ≤ L)
  have hL2x : 2 < (L : ℝ) ^ 2 * x := by
    have hbern : 1 + ((m : ℝ) - 1) * y ≤ (1 / α) ^ (m - 1) := by
      have h := one_add_pow_ge_quad hy_pos.le (m - 1)
      have hsq : 0 ≤ ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2 * y ^ 2 := by
        have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
        exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two)
          (sq_nonneg y)
      rw [h1y] at h; rw [Nat.cast_sub hm, Nat.cast_one] at h hsq; linarith
    have hden_pos : 0 < α + ((m : ℝ) - 1) * x := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have ham1 : α ^ (m - 1) ≤ α / (α + ((m : ℝ) - 1) * x) := by
      have hbern' : (α + ((m : ℝ) - 1) * x) / α ≤ 1 / α ^ (m - 1) := by
        have hrew : 1 + ((m : ℝ) - 1) * y = (α + ((m : ℝ) - 1) * x) / α := by
          dsimp only [y]; field_simp
        rwa [hrew, one_div_pow] at hbern
      rw [div_le_div_iff₀ hα_pos (pow_pos hα_pos _)] at hbern'
      rw [le_div_iff₀ hden_pos]; linarith
    rw [sum_pow_Ico_sub hα1.ne hm] at hrhs1
    have h1_sub : ((m : ℝ) - 1) * x / (α + ((m : ℝ) - 1) * x) ≤ 1 - α ^ (m - 1) := by
      have : α / (α + ((m : ℝ) - 1) * x) + ((m : ℝ) - 1) * x / (α + ((m : ℝ) - 1) * x) = 1 := by
        rw [← add_div, div_self hden_pos.ne']
      linarith
    have hlow : (2 / (m : ℝ)) * (α * ((m : ℝ) - 1) / (α + ((m : ℝ) - 1) * x)) ≤
        (2 / (m : ℝ)) * (α * (1 - α ^ (m - 1)) / (1 - α)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1_sub hα_pos.le) hx_pos.le
      have hrew : α * (((m : ℝ) - 1) * x / (α + ((m : ℝ) - 1) * x)) / x =
          α * ((m : ℝ) - 1) / (α + ((m : ℝ) - 1) * x) := by
        have : x ≠ 0 := hx_pos.ne'; field_simp
      dsimp only [x] at hdiv ⊢; rwa [hrew] at hdiv
    have hlt1 := lt_of_le_of_lt hlow hrhs1
    rw [div_mul_div_comm, div_lt_one (mul_pos hmc_pos hden_pos)] at hlt1
    have h2L : (2 : ℝ) * (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * L ≤ m)
    have hm2L : (m : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * L + 1)
    exact cutoff_L2x_gt_two hL7 h2L hm2L hx_pos
      (by simpa [show α = 1 - x by dsimp only [x]; ring] using hlt1)
  have hu_lo : max 0 (1 - (L : ℝ) * x) ≤ α ^ L := by
    have hlo_x := one_sub_pow_ge_linear (show x ≤ 1 by dsimp only [x]; linarith) L
    exact max_le (pow_nonneg hα0 L) (by simpa [x] using hlo_x)
  have hu_hi : α ^ L ≤ 2 * (1 - x) ^ 2 /
      (2 * (1 - x) ^ 2 + 2 * (L : ℝ) * x * (1 - x) + (L : ℝ) * ((L : ℝ) - 1) * x ^ 2) := by
    have hq := one_add_pow_ge_quad hy_pos.le L
    have hα_eq : 1 - x = α := by dsimp only [x]; ring
    rw [hα_eq]
    have hd_eq : 2 * α ^ 2 + 2 * (L : ℝ) * x * α + (L : ℝ) * ((L : ℝ) - 1) * x ^ 2 =
        2 * α ^ 2 * (1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2) := by
      dsimp only [y]; field_simp
    have hden_y : 0 < 1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2 := by
      have : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (sq_nonneg y)
      have : 0 ≤ (L : ℝ) * y := by positivity
      linarith
    rw [h1y, one_div_pow] at hq
    have hu' := (le_one_div (pow_pos hα_pos L) hden_y).mpr hq
    rwa [hd_eq, show 2 * α ^ 2 /
        (2 * α ^ 2 * (1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2)) =
        1 / (1 + (L : ℝ) * y + (L : ℝ) * ((L : ℝ) - 1) / 2 * y ^ 2) by field_simp]
  have hpar : ((m : ℝ) = 2 * (L : ℝ) ∧ (k : ℝ) = (L : ℝ)) ∨
      ((m : ℝ) = 2 * (L : ℝ) + 1 ∧ (k : ℝ) = (L : ℝ) + 1) := by
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; exact ⟨by exact_mod_cast (by omega : m = 2 * L), by exact_mod_cast (by omega : k = L)⟩
    · right; exact ⟨by exact_mod_cast (by omega : m = 2 * L + 1),
        by exact_mod_cast (by omega : k = L + 1)⟩
  have hQ := cutoff_quad_nonpos hL7 hL2x hx_pos (by dsimp only [x]; linarith) hpar hu_lo hu_hi
  have hα_eq : 1 - x = α := by dsimp only [x]; ring
  rw [hα_eq] at hQ
  have hscale : 0 < (m : ℝ) * ((k : ℝ) + 1) * x ^ 2 := by positivity
  have hrew : ((α ^ L + ((α * (1 - α ^ L) / x) / (m : ℝ) +
      ((α ^ 2 - α * α ^ L * (1 + ((L : ℝ) - 1) * x)) / x ^ 2) / ((m : ℝ) * ((k : ℝ) + 1)))) -
      2 * (α - (α ^ L) ^ 2) / ((m : ℝ) * x)) * ((m : ℝ) * ((k : ℝ) + 1) * x ^ 2) =
      2 * ((k : ℝ) + 1) * x * (α ^ L) ^ 2 +
        ((m : ℝ) * ((k : ℝ) + 1) * x ^ 2 - ((k : ℝ) + 1) * x * α - α * (1 + ((L : ℝ) - 1) * x)) *
          α ^ L + (α ^ 2 - ((k : ℝ) + 1) * x * α) := by
    have : (m : ℝ) ≠ 0 := hmc_pos.ne'; have : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
    have : x ≠ 0 := hx_pos.ne'; field_simp; ring
  have hdiff_le := nonpos_of_mul_nonpos_left (hrew.trans_le hQ) hscale
  linarith

private theorem mul_one_sub_pow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p m : ℕ}
    (hpm : p ≤ m) :
    (p : ℝ) * (1 - γ ^ m) ≤ (m : ℝ) * (1 - γ ^ p) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hg1 : 1 - γ ^ m = (1 - γ) * ∑ j ∈ Finset.range m, γ ^ j := by
    rw [geom_sum_eq hγ1.ne]; have : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1.ne; field_simp; ring
  have hg2 : 1 - γ ^ p = (1 - γ) * ∑ j ∈ Finset.range p, γ ^ j := by
    rw [geom_sum_eq hγ1.ne]; have : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1.ne; field_simp; ring
  rw [hg1, hg2, ← Finset.sum_range_add_sum_Ico _ hpm]
  have hlo : (p : ℝ) * γ ^ p ≤ ∑ j ∈ Finset.range p, γ ^ j :=
    (by simp : (p : ℝ) * γ ^ p = ∑ _j ∈ Finset.range p, γ ^ p).trans_le
      (Finset.sum_le_sum fun j hj ↦
        pow_le_pow_of_le_one hγ0 hγ1.le (Nat.le_of_lt (Finset.mem_range.mp hj)))
  have hhi : ∑ j ∈ Finset.Ico p m, γ ^ j ≤ ((m : ℝ) - p) * γ ^ p :=
    (Finset.sum_le_sum fun j hj ↦ pow_le_pow_of_le_one hγ0 hγ1.le (Finset.mem_Ico.mp hj).1).trans_eq
      (by simp [Nat.cast_sub hpm])
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hmp0 : 0 ≤ (m : ℝ) - p := sub_nonneg.mpr (Nat.cast_le.mpr hpm)
  have hdiff : (p : ℝ) * (∑ j ∈ Finset.range p, γ ^ j + ∑ j ∈ Finset.Ico p m, γ ^ j) ≤
      (m : ℝ) * ∑ j ∈ Finset.range p, γ ^ j := by
    nlinarith [mul_le_mul_of_nonneg_left hlo hmp0, mul_le_mul_of_nonneg_left hhi hp0]
  nlinarith

theorem exists_windowedDiscounted_cutoff {m : ℕ} (hm : 1 ≤ m) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ k ∈ Finset.Icc 1 m,
      (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
          ∑ i ∈ Finset.Ico k m, α ^ (m - i) * ((1 - γ) / (1 - γ ^ (i + 1))) ≤
        2 * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i) := by
  obtain ⟨k, hk_mem, hk_le⟩ := exists_windowedUniform_cutoff hm hα0 hα1
  refine ⟨k, hk_mem, ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γm : 0 < 1 - γ ^ m := sub_pos.mpr (pow_lt_one₀ hγ0 hγ1 (by omega))
  let F : ℝ := (m : ℝ) * (1 - γ) / (1 - γ ^ m)
  have hF_ge1 : 1 ≤ F := (one_le_div h1γm).mpr (by simpa using mul_one_sub_pow_le hγ0 hγ1 hm)
  have h1 : (if k = 1 then (0 : ℝ) else α ^ (m - k)) ≤
      F * (if k = 1 then (0 : ℝ) else α ^ (m - k)) := by
    have hnn : 0 ≤ (if k = 1 then (0 : ℝ) else α ^ (m - k)) := by split_ifs <;> positivity
    nlinarith
  have h2 : ∑ i ∈ Finset.Ico k m, α ^ (m - i) * ((1 - γ) / (1 - γ ^ (i + 1))) ≤
      F * ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i + 1 ≤ m := (Finset.mem_Ico.mp hi).2
    have h1γi : 0 < 1 - γ ^ (i + 1) := sub_pos.mpr (pow_lt_one₀ hγ0 hγ1 (by omega))
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hfac : (1 - γ) / (1 - γ ^ (i + 1)) ≤ F / ((i : ℝ) + 1) := by
      dsimp only [F]; rw [div_div, div_le_div_iff₀ h1γi (mul_pos h1γm hi_pos)]
      have h := mul_one_sub_pow_le hγ0 hγ1 him; push_cast at h; nlinarith
    rw [show F * (α ^ (m - i) / ((i : ℝ) + 1)) = α ^ (m - i) * (F / ((i : ℝ) + 1)) by ring]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hα0 _)
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left hk_le (by positivity)).trans_eq ?_
  dsimp only [F]; have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp

/-! ### Iteration-budget sufficiency and Remark 1 asymptotic scaling -/

theorem one_le_of_iteration_budget {ε D r : ℝ} {E : ℕ} (hε : 0 < ε) (hD : 0 < D)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hE : Nat.ceil (Real.log (ε / (ε + 2 * D)) / Real.log r) ≤ E) :
    1 ≤ E := by
  have hrat_lt : ε / (ε + 2 * D) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos_of_neg_of_neg
    (Real.log_neg (by positivity) hrat_lt) (Real.log_neg hr0 hr1)))).trans hE

theorem iteration_budget_sufficient {ε D r : ℝ} {E : ℕ} (hε : 0 < ε) (hD : 0 ≤ D)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hE : Nat.ceil (Real.log (ε / (ε + 2 * D)) / Real.log r) ≤ E) :
    D * (r ^ E / (1 - r ^ E)) ≤ ε / 2 := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · rw [zero_mul]; exact (half_pos hε).le
  have hE1 : 1 ≤ E := one_le_of_iteration_budget hε hD_pos hr0 hr1 hE
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hceil : Real.log (ε / (ε + 2 * D)) / Real.log r ≤ (E : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hE)
  have hmul : (E : ℝ) * Real.log r ≤ Real.log (ε / (ε + 2 * D)) := by
    have := mul_le_mul_of_nonpos_right hceil hlogr.le; rwa [div_mul_cancel₀ _ hlogr.ne] at this
  have hrE_le : r ^ E ≤ ε / (ε + 2 * D) := by
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_nat_mul, Real.exp_log hr0, Real.exp_log (by positivity)] at hexp
  have h1rE : 0 < 1 - r ^ E := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  rw [mul_div_assoc', div_le_div_iff₀ h1rE zero_lt_two]
  rw [le_div_iff₀ (by positivity)] at hrE_le; linarith

theorem isTheta_iteration_budget_fixed_stepsize {C' r : ℝ} (hC : 0 < C')
    (hr0 : 0 < r) (hr1 : r < 1) :
    (fun ε : ℝ ↦ Real.log (ε / (ε + C')) / Real.log r) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
  have hlogr : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  rw [isTheta_comm]
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := -(1 / Real.log r)) ?_
    (neg_ne_zero.mpr (one_div_ne_zero hlogr))
  have hlog_inv : Tendsto (fun ε : ℝ ↦ (Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hlog_shift : Tendsto (fun ε : ℝ ↦ Real.log (ε + C')) (𝓝[>] 0) (𝓝 (Real.log C')) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ Real.log (ε + C')) 0 :=
      (Real.continuousAt_log (by positivity)).comp (continuousAt_id.add continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hquo : Tendsto (fun ε : ℝ ↦ Real.log (ε + C') * (Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlog_shift.mul hlog_inv
  have hlim : Tendsto
      (fun ε : ℝ ↦ -(1 / Real.log r) * (1 - Real.log (ε + C') * (Real.log ε)⁻¹))
      (𝓝[>] 0) (𝓝 (-(1 / Real.log r) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hquo)
  simp only [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
  have hlogε : Real.log ε ≠ 0 := (Real.log_neg hε0 hε1).ne
  rw [Real.log_div hε0.ne' (by positivity), one_div ε, Real.log_inv]; field_simp

theorem isTheta_neg_log_one_sub_mul {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    (fun ε : ℝ ↦ -Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ ε) := by
  rw [isTheta_comm]
  have hderiv : HasDerivAt (fun ε : ℝ ↦ -Real.log (1 - c * ε * μ)) (c * μ) 0 := by
    have hinner : HasDerivAt (fun ε : ℝ ↦ 1 - c * ε * μ) (-(c * μ)) 0 := by
      simpa using HasDerivAt.const_sub 1 (((hasDerivAt_id (0 : ℝ)).const_mul c).mul_const μ)
    have hlog := (hinner.log (by norm_num)).neg
    simpa [Pi.neg_def] using hlog
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := c * μ) ?_ (by positivity)
  refine hderiv.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [smul_eq_mul, div_eq_inv_mul]

theorem isTheta_iteration_budget_linear_stepsize {C' c μ : ℝ} (hC : 0 < C')
    (hc : 0 < c) (hμ : 0 < μ) :
    (fun ε : ℝ ↦ Real.log (ε / (ε + C')) / Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε) / ε) := by
  have hnum : (fun ε : ℝ ↦ -Real.log (ε / (ε + C'))) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
    have h := isTheta_iteration_budget_fixed_stepsize hC (r := Real.exp (-1))
      (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa [Real.log_exp, div_neg, div_one] using h
  exact EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun ε ↦ by ring)
    (hnum.div (isTheta_neg_log_one_sub_mul hc hμ))

end Papers.arxiv_2608_09565

end
