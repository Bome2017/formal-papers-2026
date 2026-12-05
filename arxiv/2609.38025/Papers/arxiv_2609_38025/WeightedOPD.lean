/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Tianze Wang, Linjun Zhang,
   Yifan Hu, "Dr. OPD: Learning What to Follow for Optimal On-Policy Distillation of Large
   Language Models", arXiv:2609.38025 (v1), https://arxiv.org/abs/2609.38025. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Weighted On-Policy Distillation Objective and Sampled-Token Gradient

Formalizes the weighted Kullback--Leibler divergence (I-divergence), the weighted on-policy
distillation (OPD) objective, validity and reduction to vanilla OPD (`thm:weighted_opd_validity`),
the two-token counterexample showing necessity of the linear correction (`app:weighted_validity`),
and the sampled-token gradient derivation (`eq:weighted_opd_gradient`, `app:weighted_gradient`)
from `main.tex` (`arXiv:2609.38025v1`).

## Main declarations

* `Papers.arxiv_2609_38025.weightedKLDiv`: token-weighted generalized KL divergence
  `∑ v, w s v * Optimization.klDivergenceScalar (p v) (q v)`.
* `Papers.arxiv_2609_38025.vanillaKLDiv`: standard reverse KL divergence
  `∑ v, p v * Real.log (p v / q v)`.
* `Papers.arxiv_2609_38025.weightedKLDiv_nonneg`,
  `Papers.arxiv_2609_38025.weightedKLDiv_eq_zero_iff`,
  `Papers.arxiv_2609_38025.weightedKLDiv_one_eq_vanillaKLDiv`: token-level nonnegativity,
  characterization of equality, and reduction to standard reverse KL at unit weights.
* `Papers.arxiv_2609_38025.uncorrectedWeightedKL_counterexample`: concrete two-token witness
  showing `∑ v, w v * p v * Real.log (p v / q v) < 0` without the linear correction.
* `Papers.arxiv_2609_38025.weightedOPDObjective`,
  `Papers.arxiv_2609_38025.weightedOPDObjective_nonneg`,
  `Papers.arxiv_2609_38025.weightedOPDObjective_eq_zero_iff`,
  `weightedOPDObjective_one_eq_vanilla`: weighted OPD objective and validity theorem.
* `Papers.arxiv_2609_38025.teacherCorrection`,
  `Papers.arxiv_2609_38025.gradient_log_comp_eq`,
  `Papers.arxiv_2609_38025.hasFDerivAt_weightedKLDiv`,
  `Papers.arxiv_2609_38025.neg_grad_weightedOPDObjective_eq`,
  `Papers.arxiv_2609_38025.hasFDerivAt_unbiasedSampledLoss`,
  `Papers.arxiv_2609_38025.neg_grad_unbiasedSampledLoss_eq`: teacher correction `g_t`,
  sampled-token gradient identity, and unbiased sampled loss
  gradient.

## Source correspondence

From `main.tex`:

* `\label{eq:plain_opd}`: `vanillaKLDiv`, `vanillaOPDObjective`.
* `\label{def:weighted_kl}`, `\label{eq:weighted_kl}`: `weightedKLDiv`.
* `\label{thm:weighted_opd_validity}`, `\label{app:weighted_validity}`:
  `weightedKLDiv_nonneg`, `weightedKLDiv_eq_zero_iff`, `weightedOPDObjective_nonneg`,
  `weightedOPDObjective_eq_zero_iff`, `weightedOPDObjective_one_eq_vanilla`,
  `uncorrectedWeightedKL_counterexample`.
* `\label{eq:weighted_opd_gradient}`, `\label{app:weighted_gradient}`:
  `teacherCorrection`, `gradient_log_comp_eq`, `hasFDerivAt_weightedKLDiv`,
  `neg_grad_weightedOPDObjective_eq`, `unbiasedSampledLoss`, `unbiasedSampledLoss_cond_expectation`,
  `hasFDerivAt_unbiasedSampledLoss`, `neg_grad_unbiasedSampledLoss_eq`,
  `hasDerivAt_log_prob_along_teacherCorrection`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2609_38025

private lemma list_sum_eq_zero_iff_of_nonneg :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → (l.sum = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | a :: l, h => by
    have ha : 0 ≤ a := h a (List.mem_cons.mpr (.inl rfl))
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ h x (List.mem_cons.mpr (.inr hx))
    have hsum_nonneg : 0 ≤ l.sum := List.sum_nonneg hl
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro hsum
      have ha0 : a = 0 := by linarith
      have hl0 : l.sum = 0 := by linarith
      exact ⟨ha0, (list_sum_eq_zero_iff_of_nonneg hl).mp hl0⟩
    · rintro ⟨ha0, hl0⟩
      rw [ha0, (list_sum_eq_zero_iff_of_nonneg hl).mpr hl0, add_zero]

/-! ### Scalar I-divergence derivative and token-weighted KL divergence -/

/-- Derivative of `a ↦ Optimization.klDivergenceScalar a b` at `a > 0` for `b > 0`:
`(d/da)(a log(a / b) + b - a) = log(a / b)`. -/
theorem hasDerivAt_klDivergenceScalar_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ Optimization.klDivergenceScalar x b) (Real.log (a / b)) a := by
  have hdiv : HasDerivAt (fun x ↦ x / b) (1 / b) a := (hasDerivAt_id' a).div_const b
  have hlog : HasDerivAt (fun x ↦ Real.log (x / b)) ((1 / b) / (a / b)) a :=
    HasDerivAt.log hdiv (div_pos ha hb).ne'
  have hmul : HasDerivAt (fun x ↦ x * Real.log (x / b))
      (1 * Real.log (a / b) + a * ((1 / b) / (a / b))) a :=
    (hasDerivAt_id' a).mul hlog
  have hsub : HasDerivAt (fun x ↦ x * Real.log (x / b) + b - x)
      (1 * Real.log (a / b) + a * ((1 / b) / (a / b)) - 1) a :=
    (hmul.add_const b).sub (hasDerivAt_id' a)
  have hEq : (fun x ↦ Optimization.klDivergenceScalar x b) =
      (fun x ↦ x * Real.log (x / b) + b - x) :=
    funext fun x ↦ Optimization.klDivergenceScalar_def x b
  rw [hEq]
  convert hsub using 1
  field_simp [ha.ne', hb.ne']
  ring

/-- Token-weighted generalized KL divergence (I-divergence) at context `s`:
`∑ v, w s v * (p v * log (p v / q v) - p v + q v)`. -/
def weightedKLDiv {S V : Type*} [Fintype V] (w : S → V → ℝ) (s : S) (p q : V → ℝ) : ℝ :=
  ∑ v : V, w s v * Optimization.klDivergenceScalar (p v) (q v)

/-- Unfolding lemma for `weightedKLDiv`. -/
theorem weightedKLDiv_def {S V : Type*} [Fintype V] (w : S → V → ℝ) (s : S) (p q : V → ℝ) :
    weightedKLDiv w s p q = ∑ v : V, w s v * Optimization.klDivergenceScalar (p v) (q v) := rfl

/-- Standard (unweighted) reverse KL divergence `∑ v, p v * log (p v / q v)`. -/
def vanillaKLDiv {V : Type*} [Fintype V] (p q : V → ℝ) : ℝ :=
  ∑ v : V, p v * Real.log (p v / q v)

/-- Unfolding lemma for `vanillaKLDiv`. -/
theorem vanillaKLDiv_def {V : Type*} [Fintype V] (p q : V → ℝ) :
    vanillaKLDiv p q = ∑ v : V, p v * Real.log (p v / q v) := rfl

/-- Nonnegativity of `weightedKLDiv` when weights and teacher probabilities are positive and
student probabilities are nonnegative. -/
theorem weightedKLDiv_nonneg {S V : Type*} [Fintype V] {w : S → V → ℝ} {s : S} {p q : V → ℝ}
    (hw : ∀ v, 0 < w s v) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 < q v) :
    0 ≤ weightedKLDiv w s p q := by
  rw [weightedKLDiv_def]
  exact Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hw v).le (Optimization.klDivergenceScalar_nonneg (hp v) (hq v))

/-- `weightedKLDiv w s p q = 0` if and only if `p v = q v` for every token `v`. -/
theorem weightedKLDiv_eq_zero_iff {S V : Type*} [Fintype V] {w : S → V → ℝ} {s : S} {p q : V → ℝ}
    (hw : ∀ v, 0 < w s v) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 < q v) :
    weightedKLDiv w s p q = 0 ↔ ∀ v, p v = q v := by
  rw [weightedKLDiv_def, Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦
    mul_nonneg (hw v).le (Optimization.klDivergenceScalar_nonneg (hp v) (hq v)))]
  constructor
  · intro h v
    have hmul := h v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hmul with hw0 | hkl0
    · exact absurd hw0 (hw v).ne'
    · exact ((Optimization.klDivergenceScalar_eq_zero_iff (hp v) (hq v)).mp hkl0).symm
  · intro h v _
    rw [h v, Optimization.klDivergenceScalar_self, mul_zero]

/-- When `w s v = 1` for all `v` and `p`, `q` have equal total mass, `weightedKLDiv` reduces
to standard reverse KL divergence `vanillaKLDiv`. -/
theorem weightedKLDiv_one_eq_vanillaKLDiv {S V : Type*} [Fintype V] (s : S) {p q : V → ℝ}
    (hsum : ∑ v : V, p v = ∑ v : V, q v) :
    weightedKLDiv (fun _ _ ↦ 1) s p q = vanillaKLDiv p q := by
  rw [weightedKLDiv_def, vanillaKLDiv_def]
  simp_rw [one_mul, Optimization.klDivergenceScalar_def, add_sub_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  ring

/-- When weights depend only on context `w s v = a s`, `weightedKLDiv` factors as `a s` times
the ordinary reverse KL divergence. -/
theorem weightedKLDiv_tokenIndependent {S V : Type*} [Fintype V] (a : S → ℝ) (s : S)
    {p q : V → ℝ} (hsum : ∑ v : V, p v = ∑ v : V, q v) :
    weightedKLDiv (fun s' _ ↦ a s') s p q = a s * vanillaKLDiv p q := by
  have h1 : (∑ v : V, Optimization.klDivergenceScalar (p v) (q v)) = vanillaKLDiv p q := by
    have h := weightedKLDiv_one_eq_vanillaKLDiv s hsum
    simpa [weightedKLDiv_def] using h
  rw [weightedKLDiv_def, ← Finset.mul_sum, h1]

/-- Counterexample from Appendix `app:weighted_validity`: without the linear `- p + q`
correction, `∑ v, w v * p v * log (p v / q v)` can be strictly negative for valid distributions
`p = (1/4, 3/4)`, `q = (1/2, 1/2)`, and positive weights `w = (4, 1)`. -/
theorem uncorrectedWeightedKL_counterexample :
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → ℝ := ![4, 1]
    (∑ v : Fin 2, p v = 1) ∧ (∑ v : Fin 2, q v = 1) ∧ (∀ v, 0 < w v) ∧
      (∑ v : Fin 2, w v * p v * Real.log (p v / q v) < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro v; fin_cases v <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ := by norm_num
    have h2 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
    rw [h1, h2, Real.log_inv]
    have hlog2 : Real.log 2 > 2 / 3 := by
      have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos 1]
      have hlog : (2 : ℝ) < 3 * Real.log 2 := by
        have hlt := Real.log_lt_log (Real.exp_pos 2) hexp2
        rw [Real.log_exp, Real.log_pow] at hlt
        norm_num at hlt
        linarith
      linarith
    have hlog32 : Real.log (3 / 2) ≤ 1 / 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    linarith

/-! ### Weighted OPD objective and validity theorem (`thm:weighted_opd_validity`) -/

/-- Weighted on-policy distillation objective `D_w(θ)`, defined as the
reference expectation of the cumulative token-weighted KL divergence along sampled trajectories
`steps ω : List (S × V)`. -/
def weightedOPDObjective {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (w : S → V → ℝ) (θ : E) : ℝ :=
  ∫ ω, ((steps ω).map fun sv ↦ weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum ∂ℙ

/-- Unfolding lemma for `weightedOPDObjective`. -/
theorem weightedOPDObjective_def {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (w : S → V → ℝ) (θ : E) :
    weightedOPDObjective ℙ steps pStudent pTeacher w θ =
      ∫ ω, ((steps ω).map fun sv ↦
        weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum ∂ℙ := rfl

/-- Vanilla OPD objective `D(θ)`. -/
def vanillaOPDObjective {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θ : E) : ℝ :=
  ∫ ω, ((steps ω).map fun sv ↦ vanillaKLDiv (pStudent θ sv.1) (pTeacher sv.1)).sum ∂ℙ

/-- Unfolding lemma for `vanillaOPDObjective`. -/
theorem vanillaOPDObjective_def {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θ : E) :
    vanillaOPDObjective ℙ steps pStudent pTeacher θ =
      ∫ ω, ((steps ω).map fun sv ↦ vanillaKLDiv (pStudent θ sv.1) (pTeacher sv.1)).sum ∂ℙ := rfl

/-- Theorem 1 (`\label{thm:weighted_opd_validity}`, part 1): for any positive weight function `w`,
`D_w(θ) ≥ 0`. -/
theorem weightedOPDObjective_nonneg {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (w : S → V → ℝ) (θ : E)
    (hw : ∀ s v, 0 < w s v) (hp : ∀ s v, 0 ≤ pStudent θ s v) (hq : ∀ s v, 0 < pTeacher s v) :
    0 ≤ weightedOPDObjective ℙ steps pStudent pTeacher w θ := by
  rw [weightedOPDObjective_def]
  refine integral_nonneg fun ω ↦ List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨sv, _, rfl⟩
  exact weightedKLDiv_nonneg (hw sv.1) (hp sv.1) (hq sv.1)

/-- Theorem 1 (`\label{thm:weighted_opd_validity}`, part 2): under integrability, `D_w(θ) = 0`
if and only if `p_θ(v | s) = p^*(v | s)` for every token `v` at `ℙ`-almost every visited
context `s`. -/
theorem weightedOPDObjective_eq_zero_iff {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    {ℙ : Measure Ω} {steps : Ω → List (S × V)}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {w : S → V → ℝ} {θ : E}
    (hw : ∀ s v, 0 < w s v) (hp : ∀ s v, 0 ≤ pStudent θ s v) (hq : ∀ s v, 0 < pTeacher s v)
    (hint : Integrable (fun ω ↦ ((steps ω).map fun sv ↦
      weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum) ℙ) :
    weightedOPDObjective ℙ steps pStudent pTeacher w θ = 0 ↔
      ∀ᵐ ω ∂ℙ, ∀ sv ∈ steps ω, ∀ v : V, pStudent θ sv.1 v = pTeacher sv.1 v := by
  have hnonneg : 0 ≤ᵐ[ℙ] fun ω ↦ ((steps ω).map fun sv ↦
      weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum :=
    Eventually.of_forall fun ω ↦ List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨sv, _, rfl⟩
      exact weightedKLDiv_nonneg (hw sv.1) (hp sv.1) (hq sv.1)
  rw [weightedOPDObjective_def, integral_eq_zero_iff_of_nonneg_ae hnonneg hint]
  refine Filter.eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  change ((steps ω).map fun sv ↦
    weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum = (0 : ℝ) ↔ _
  have hlist_nonneg : ∀ x ∈ (steps ω).map (fun sv ↦
      weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)), 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨sv, _, rfl⟩
    exact weightedKLDiv_nonneg (hw sv.1) (hp sv.1) (hq sv.1)
  rw [list_sum_eq_zero_iff_of_nonneg hlist_nonneg]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun sv _ ↦ ?_
  exact weightedKLDiv_eq_zero_iff (hw sv.1) (hp sv.1) (hq sv.1)

/-- Theorem 1 (`\label{thm:weighted_opd_validity}`, part 3): when `w(s, v) ≡ 1`, weighted OPD
reduces to vanilla OPD. -/
theorem weightedOPDObjective_one_eq_vanilla {Ω S V E : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θ : E)
    (hp_sum : ∀ s, ∑ v : V, pStudent θ s v = 1) (hq_sum : ∀ s, ∑ v : V, pTeacher s v = 1) :
    weightedOPDObjective ℙ steps pStudent pTeacher (fun _ _ ↦ 1) θ =
      vanillaOPDObjective ℙ steps pStudent pTeacher θ := by
  rw [weightedOPDObjective_def, vanillaOPDObjective_def]
  congr 1 with ω
  congr 1
  refine List.map_congr_left fun sv _ ↦ ?_
  exact weightedKLDiv_one_eq_vanillaKLDiv sv.1 ((hp_sum sv.1).trans (hq_sum sv.1).symm)

/-! ### Sampled-token gradient derivation (`eq:weighted_opd_gradient`, `app:weighted_gradient`) -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Token-level teacher correction `g_t = log(p^*(v | s) / p_{\bar\theta}(v | s)) • ∇_θ log p`. -/
def teacherCorrection {S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar : E) (s : S) (v : V) : E :=
  Real.log (pTeacher s v / pStudent θbar s v) •
    gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar

/-- Unfolding lemma for `teacherCorrection`. -/
theorem teacherCorrection_def {S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar : E) (s : S) (v : V) :
    teacherCorrection pStudent pTeacher θbar s v =
      Real.log (pTeacher s v / pStudent θbar s v) •
        gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar := rfl

/-- Chain rule for the gradient of `log ∘ f` at `θbar` when `f θbar > 0` and `f` is
differentiable at `θbar`:
`∇_θ log f(θbar) = f(θbar)⁻¹ • ∇_θ f(θbar)`. -/
theorem gradient_log_comp_eq {f : E → ℝ} {θbar : E} (hf_pos : 0 < f θbar)
    (hf_diff : DifferentiableAt ℝ f θbar) :
    gradient (fun θ ↦ Real.log (f θ)) θbar = (f θbar)⁻¹ • gradient f θbar := by
  have hf_grad : HasGradientAt f (gradient f θbar) θbar := hf_diff.hasGradientAt
  have hlog : HasDerivAt Real.log (f θbar)⁻¹ (f θbar) := Real.hasDerivAt_log hf_pos.ne'
  have hcomp_fderiv := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) θbar hlog hf_grad.hasFDerivAt
  have hcomp_grad : HasGradientAt (fun θ ↦ Real.log (f θ))
      ((f θbar)⁻¹ • gradient f θbar) θbar := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hcomp_fderiv
  exact hcomp_grad.gradient

/-- Pointwise gradient of `θ ↦ weightedKLDiv w s (pStudent θ s) (pTeacher s)` at `θbar`:
`∇_θ KL_{w(s,·)}(p_θ || p^*) = - ∑ v, p_{\bar\theta}(v | s) * w(s, v) • g_t(s, v)`. -/
theorem hasFDerivAt_weightedKLDiv {S V : Type*} [Fintype V]
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} (w : S → V → ℝ) (s : S) {θbar : E}
    (hp_pos : ∀ v, 0 < pStudent θbar s v) (hq_pos : ∀ v, 0 < pTeacher s v)
    (hdiff : ∀ v, DifferentiableAt ℝ (fun θ ↦ pStudent θ s v) θbar) :
    HasFDerivAt (fun θ ↦ weightedKLDiv w s (pStudent θ s) (pTeacher s))
      (innerSL ℝ (- ∑ v : V,
        (pStudent θbar s v * w s v) • teacherCorrection pStudent pTeacher θbar s v)) θbar := by
  have hterm : ∀ v : V, HasFDerivAt
      (fun θ ↦ w s v * Optimization.klDivergenceScalar (pStudent θ s v) (pTeacher s v))
      (innerSL ℝ (- ((pStudent θbar s v * w s v) •
        teacherCorrection pStudent pTeacher θbar s v))) θbar := by
    intro v
    have hkl : HasDerivAt (fun x ↦ Optimization.klDivergenceScalar x (pTeacher s v))
        (Real.log (pStudent θbar s v / pTeacher s v)) (pStudent θbar s v) :=
      hasDerivAt_klDivergenceScalar_left (hp_pos v) (hq_pos v)
    have hp_fderiv : HasFDerivAt (fun θ ↦ pStudent θ s v)
        (innerSL ℝ (gradient (fun θ ↦ pStudent θ s v) θbar)) θbar :=
      (hdiff v).hasGradientAt.hasFDerivAt
    have hcomp := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) θbar hkl hp_fderiv
    have hsmul := hcomp.const_smul (w s v)
    have hlog_grad : gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar =
        (pStudent θbar s v)⁻¹ • gradient (fun θ ↦ pStudent θ s v) θbar :=
      gradient_log_comp_eq (hp_pos v) (hdiff v)
    have hvec : w s v • (Real.log (pStudent θbar s v / pTeacher s v) •
        gradient (fun θ ↦ pStudent θ s v) θbar) =
        -((pStudent θbar s v * w s v) • teacherCorrection pStudent pTeacher θbar s v) := by
      have hlog_inv : Real.log (pTeacher s v / pStudent θbar s v) =
          -Real.log (pStudent θbar s v / pTeacher s v) := by
        rw [← Real.log_inv, inv_div]
      have hpne : pStudent θbar s v ≠ 0 := (hp_pos v).ne'
      simp only [teacherCorrection_def, hlog_inv, hlog_grad, smul_smul]
      field_simp [hpne]
      rw [neg_smul, neg_neg]
    refine hsmul.congr_fderiv ?_
    rw [← hvec, map_smul, map_smul]
  have hsum := HasFDerivAt.sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
  have hsum' : HasFDerivAt (fun θ ↦ weightedKLDiv w s (pStudent θ s) (pTeacher s))
      (∑ i, (innerSL ℝ) (-((pStudent θbar s i * w s i) •
        teacherCorrection pStudent pTeacher θbar s i))) θbar := by
    convert hsum using 1
    ext θ
    simp [weightedKLDiv_def]
  refine hsum'.congr_fderiv ?_
  simp only [map_neg, map_sum, Finset.sum_neg_distrib]

private lemma neg_list_map_sum {α M : Type*} [AddCommGroup M] (f : α → M) (l : List α) :
    -(l.map f).sum = (l.map fun x ↦ -f x).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, add_comm]

/-- Negative gradient identity: assuming positivity of the reference student and teacher
probabilities, local differentiability of `θ ↦ pStudent θ s v`, differentiation under the
reference expectation (Assumption 1(i)), and the on-policy sampling law
`y_t ~ p_{\bar\theta}(·|s_t)` (where conditional expectation over the sampled next token `y_t`
at context `s_t` replaces any context--token integrand `φ s_t y_t` by
`∑ v, p_{\bar\theta}(v | s_t) • φ s_t v`), we obtain `-∇ D_w(\bar\theta) = 𝔼[∑_t w_t g_t]`. -/
theorem neg_grad_weightedOPDObjective_eq {Ω S V : Type*} [MeasurableSpace Ω] [Fintype V]
    (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (w : S → V → ℝ) (θbar : E)
    (hp_pos : ∀ s v, 0 < pStudent θbar s v) (hq_pos : ∀ s v, 0 < pTeacher s v)
    (hdiff : ∀ s v, DifferentiableAt ℝ (fun θ ↦ pStudent θ s v) θbar)
    (hF' : Ω → E →L[ℝ] ℝ)
    (hstep_deriv : ∀ ω, HasFDerivAt
      (fun θ ↦ ((steps ω).map fun sv ↦
        weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum)
      (hF' ω) θbar)
    (hF'_int : Integrable hF' ℙ)
    (hinterchange : HasFDerivAt
      (weightedOPDObjective ℙ steps pStudent pTeacher w) (∫ ω, hF' ω ∂ℙ) θbar)
    (hon_policy : ∀ φ : S → V → E,
      (∫ ω, ((steps ω).map fun sv ↦ ∑ v : V, pStudent θbar sv.1 v • φ sv.1 v).sum ∂ℙ) =
        ∫ ω, ((steps ω).map fun sv ↦ φ sv.1 sv.2).sum ∂ℙ) :
    -gradient (weightedOPDObjective ℙ steps pStudent pTeacher w) θbar =
      ∫ ω, ((steps ω).map fun sv ↦
        w sv.1 sv.2 • teacherCorrection pStudent pTeacher θbar sv.1 sv.2).sum ∂ℙ := by
  let term : S → E := fun s ↦
    - ∑ v : V, (pStudent θbar s v * w s v) •
      teacherCorrection pStudent pTeacher θbar s v
  let trajDeriv : Ω → E := fun ω ↦ ((steps ω).map fun sv ↦ term sv.1).sum
  let toDualL : E →ₗᵢ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearIsometry
  let fromDualL : StrongDual ℝ E →ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry
  have hF'_eq : ∀ ω, hF' ω = toDualL (trajDeriv ω) := fun ω ↦ by
    have htraj : HasFDerivAt
        (fun θ ↦ ((steps ω).map fun sv ↦
          weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum)
        (innerSL ℝ (trajDeriv ω)) θbar := by
      have hlist : ∀ l : List (S × V), HasFDerivAt
          (fun θ ↦ (l.map fun sv ↦
            weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum)
          (innerSL ℝ ((l.map fun sv ↦ term sv.1).sum)) θbar := by
        intro l
        induction l with
        | nil =>
          simpa using hasFDerivAt_const (0 : ℝ) θbar
        | cons sv tl ih =>
          have hhd := hasFDerivAt_weightedKLDiv w sv.1 (hp_pos sv.1) (hq_pos sv.1) (hdiff sv.1)
          have hsum := hhd.add ih
          refine hsum.congr_fderiv ?_
          simp only [List.map_cons, List.sum_cons, map_add, term]
      exact hlist (steps ω)
    exact (hstep_deriv ω).unique htraj
  have htraj_eq : trajDeriv = fun ω ↦ fromDualL (hF' ω) := funext fun ω ↦ by
    rw [hF'_eq ω]
    exact ((InnerProductSpace.toDual ℝ E).symm_apply_apply (trajDeriv ω)).symm
  have htraj_int : Integrable trajDeriv ℙ := by
    rw [htraj_eq]
    exact fromDualL.toContinuousLinearMap.integrable_comp hF'_int
  have hint_eq : ∫ ω, hF' ω ∂ℙ = innerSL ℝ (∫ ω, trajDeriv ω ∂ℙ) := by
    have hF'_eq' : hF' = fun ω ↦ toDualL (trajDeriv ω) := funext hF'_eq
    rw [hF'_eq']
    exact toDualL.integral_comp_comm trajDeriv
  have hgrad_obj : HasGradientAt (weightedOPDObjective ℙ steps pStudent pTeacher w)
      (∫ ω, trajDeriv ω ∂ℙ) θbar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hinterchange using 1
    exact hint_eq.symm
  rw [hgrad_obj.gradient, ← integral_neg]
  have hneg_traj : (fun ω ↦ -trajDeriv ω) = fun ω ↦ ((steps ω).map fun sv ↦
      ∑ v : V, pStudent θbar sv.1 v •
        (w sv.1 v • teacherCorrection pStudent pTeacher θbar sv.1 v)).sum := by
    funext ω
    dsimp only [trajDeriv]
    rw [neg_list_map_sum]
    congr 1
    refine List.map_congr_left fun sv _ ↦ ?_
    dsimp only [term]
    rw [neg_neg]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [smul_smul]
  rw [hneg_traj]
  exact hon_policy (fun s v ↦ w s v • teacherCorrection pStudent pTeacher θbar s v)

/-- Unbiased sampled loss `D̂_w(θ; x, y)` with fixed importance
weights `w(s_t, y_t) / p_{\bar\theta}(y_t | s_t)`. -/
def unbiasedSampledLoss {S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (w : S → V → ℝ) (θbar θ : E) (traj : List (S × V)) : ℝ :=
  (traj.map fun sv ↦
    (w sv.1 sv.2 / pStudent θbar sv.1 sv.2) *
      Optimization.klDivergenceScalar (pStudent θ sv.1 sv.2) (pTeacher sv.1 sv.2)).sum

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Conditional expectation of the single-step unbiased sampled loss under `y ~ p_{\bar\theta}(·|s)`
recovers `weightedKLDiv w s (pStudent θ s) (pTeacher s)`. -/
theorem unbiasedSampledLoss_cond_expectation {S V : Type*} [Fintype V]
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (w : S → V → ℝ) (θbar θ : E) (s : S)
    (hp_pos : ∀ v, 0 < pStudent θbar s v) :
    (∑ v : V, pStudent θbar s v *
      ((w s v / pStudent θbar s v) *
        Optimization.klDivergenceScalar (pStudent θ s v) (pTeacher s v))) =
      weightedKLDiv w s (pStudent θ s) (pTeacher s) := by
  rw [weightedKLDiv_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hpne : pStudent θbar s v ≠ 0 := (hp_pos v).ne'
  calc pStudent θbar s v * ((w s v / pStudent θbar s v) *
        Optimization.klDivergenceScalar (pStudent θ s v) (pTeacher s v))
      = (pStudent θbar s v / pStudent θbar s v) *
          (w s v * Optimization.klDivergenceScalar (pStudent θ s v) (pTeacher s v)) := by ring
    _ = w s v * Optimization.klDivergenceScalar (pStudent θ s v) (pTeacher s v) := by
        rw [div_self hpne, one_mul]

/-- Fréchet derivative of the unbiased importance-weighted trajectory loss at `θbar`:
`∇_θ D̂_w(\bar\theta; x, y) = - ∑_t w(s_t, y_t) g_t(s_t, y_t)`. -/
theorem hasFDerivAt_unbiasedSampledLoss {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} (w : S → V → ℝ) {θbar : E}
    (traj : List (S × V))
    (hp_pos : ∀ sv ∈ traj, 0 < pStudent θbar sv.1 sv.2)
    (hq_pos : ∀ sv ∈ traj, 0 < pTeacher sv.1 sv.2)
    (hdiff : ∀ sv ∈ traj, DifferentiableAt ℝ (fun θ ↦ pStudent θ sv.1 sv.2) θbar) :
    HasFDerivAt (fun θ ↦ unbiasedSampledLoss pStudent pTeacher w θbar θ traj)
      (innerSL ℝ (- (traj.map fun sv ↦
        w sv.1 sv.2 • teacherCorrection pStudent pTeacher θbar sv.1 sv.2).sum)) θbar := by
  induction traj with
  | nil =>
    simpa [unbiasedSampledLoss] using hasFDerivAt_const (0 : ℝ) θbar
  | cons sv tl ih =>
    have hp_hd : 0 < pStudent θbar sv.1 sv.2 := hp_pos sv (List.mem_cons.mpr (.inl rfl))
    have hq_hd : 0 < pTeacher sv.1 sv.2 := hq_pos sv (List.mem_cons.mpr (.inl rfl))
    have hdiff_hd : DifferentiableAt ℝ (fun θ ↦ pStudent θ sv.1 sv.2) θbar :=
      hdiff sv (List.mem_cons.mpr (.inl rfl))
    have hkl : HasDerivAt (fun x ↦ Optimization.klDivergenceScalar x (pTeacher sv.1 sv.2))
        (Real.log (pStudent θbar sv.1 sv.2 / pTeacher sv.1 sv.2))
        (pStudent θbar sv.1 sv.2) :=
      hasDerivAt_klDivergenceScalar_left hp_hd hq_hd
    have hp_fderiv : HasFDerivAt (fun θ ↦ pStudent θ sv.1 sv.2)
        (innerSL ℝ (gradient (fun θ ↦ pStudent θ sv.1 sv.2) θbar)) θbar :=
      hdiff_hd.hasGradientAt.hasFDerivAt
    have hcomp := (HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) θbar hkl hp_fderiv).const_smul
      (w sv.1 sv.2 / pStudent θbar sv.1 sv.2)
    have hlog_grad : gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar =
        (pStudent θbar sv.1 sv.2)⁻¹ • gradient (fun θ ↦ pStudent θ sv.1 sv.2) θbar :=
      gradient_log_comp_eq hp_hd hdiff_hd
    have hvec : (w sv.1 sv.2 / pStudent θbar sv.1 sv.2) •
        (Real.log (pStudent θbar sv.1 sv.2 / pTeacher sv.1 sv.2) •
          gradient (fun θ ↦ pStudent θ sv.1 sv.2) θbar) =
        -(w sv.1 sv.2 • teacherCorrection pStudent pTeacher θbar sv.1 sv.2) := by
      have hlog_inv : Real.log (pTeacher sv.1 sv.2 / pStudent θbar sv.1 sv.2) =
          -Real.log (pStudent θbar sv.1 sv.2 / pTeacher sv.1 sv.2) := by
        rw [← Real.log_inv, inv_div]
      simp only [teacherCorrection_def, hlog_inv, hlog_grad, smul_smul]
      have hpne : pStudent θbar sv.1 sv.2 ≠ 0 := hp_hd.ne'
      field_simp [hpne]
      rw [neg_smul, neg_neg]
    have hhd : HasFDerivAt
        (fun θ ↦ (w sv.1 sv.2 / pStudent θbar sv.1 sv.2) *
          Optimization.klDivergenceScalar (pStudent θ sv.1 sv.2) (pTeacher sv.1 sv.2))
        (innerSL ℝ (-(w sv.1 sv.2 •
          teacherCorrection pStudent pTeacher θbar sv.1 sv.2))) θbar := by
      refine hcomp.congr_fderiv ?_
      rw [← hvec, map_smul, map_smul]
    have htl := ih
      (fun x hx ↦ hp_pos x (List.mem_cons.mpr (.inr hx)))
      (fun x hx ↦ hq_pos x (List.mem_cons.mpr (.inr hx)))
      (fun x hx ↦ hdiff x (List.mem_cons.mpr (.inr hx)))
    convert hhd.add htl using 1
    · ext θ
      simp [unbiasedSampledLoss]
    · simp only [List.map_cons, List.sum_cons, neg_add, map_add]

/-- Negative gradient of the unbiased importance-weighted trajectory loss at `θbar`: `-∇_θ
D̂_w(\bar\theta; x, y) = ∑_t w_t g_t`. -/
theorem neg_grad_unbiasedSampledLoss_eq {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} (w : S → V → ℝ) {θbar : E}
    (traj : List (S × V))
    (hp_pos : ∀ sv ∈ traj, 0 < pStudent θbar sv.1 sv.2)
    (hq_pos : ∀ sv ∈ traj, 0 < pTeacher sv.1 sv.2)
    (hdiff : ∀ sv ∈ traj, DifferentiableAt ℝ (fun θ ↦ pStudent θ sv.1 sv.2) θbar) :
    -gradient (fun θ ↦ unbiasedSampledLoss pStudent pTeacher w θbar θ traj) θbar =
      (traj.map fun sv ↦ w sv.1 sv.2 • teacherCorrection pStudent pTeacher θbar sv.1 sv.2).sum := by
  have hgrad : HasGradientAt (fun θ ↦ unbiasedSampledLoss pStudent pTeacher w θbar θ traj)
      (- (traj.map fun sv ↦
        w sv.1 sv.2 • teacherCorrection pStudent pTeacher θbar sv.1 sv.2).sum) θbar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hasFDerivAt_unbiasedSampledLoss w traj hp_pos hq_pos hdiff
  rw [hgrad.gradient, neg_neg]

/-- Local log-probability directional derivative along the teacher correction `g_t`:
`(d/dε)|_{ε=0} log p_{\bar\theta + ε g_t}(y_t | s_t) = log(p^* / p_{\bar\theta}) * ‖z_t‖^2`. -/
theorem hasDerivAt_log_prob_along_teacherCorrection {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {θbar : E} {s : S} {v : V}
    (hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ s v))
      (gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar) θbar) :
    HasDerivAt
      (fun ε : ℝ ↦ Real.log (pStudent
        (θbar + ε • teacherCorrection pStudent pTeacher θbar s v) s v))
      (Real.log (pTeacher s v / pStudent θbar s v) *
        ‖gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar‖ ^ 2) 0 := by
  let g := teacherCorrection pStudent pTeacher θbar s v
  let z := gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar
  have hline : HasDerivAt (fun ε : ℝ ↦ θbar + ε • g) g 0 := by
    have hsmul : HasDerivAt (fun ε : ℝ ↦ ε • g) g 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const g
    simpa using hsmul.const_add θbar
  have hgrad0 : HasFDerivAt (fun θ ↦ Real.log (pStudent θ s v)) (innerSL ℝ z)
      (θbar + (0 : ℝ) • g) := by
    rw [zero_smul, add_zero]
    exact hgrad.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ Real.log (pStudent (θbar + ε • g) s v)) ⟪z, g⟫ 0 := by
    simpa [Function.comp_def] using (hgrad0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  convert hcomp using 1
  simp only [g, z, teacherCorrection_def, inner_smul_right, real_inner_self_eq_norm_sq]

end Gradient

end Papers.arxiv_2609_38025
