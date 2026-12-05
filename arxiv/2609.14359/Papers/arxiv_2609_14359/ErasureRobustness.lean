/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14359.MeasureSpaceJensen
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration

/-!
# Applications to Random and Deterministic Erasures

This module formalizes Section 2.4 of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and
David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their applications*
(`arXiv:2609.14359`), under standard Lean axioms:

1. **Random erasure error decomposition** (Theorem 2.9):
   `IsBernoulliRV`, `randomErasureError`, and `expected_randomErasureError_norm_sq`.
2. **Deterministic erasure `L^p` lower bound** (Proposition 2.10):
   `erasedIntegralOp`, `retainedMass`, `deterministic_erasure_eLpNorm_ge`, and
   `deterministic_erasure_eLpNorm_eq_iff`.
3. **Uniform erasure robustness** (Corollary 2.11):
   `uniform_erasure_robustness`.

## Main declarations

* `Papers.arxiv_2609_14359.IsBernoulliRV`
* `Papers.arxiv_2609_14359.randomErasureError`
* `Papers.arxiv_2609_14359.expected_randomErasureError_norm_sq`
* `Papers.arxiv_2609_14359.erasedIntegralOp`, `Papers.arxiv_2609_14359.retainedMass`
* `Papers.arxiv_2609_14359.deterministic_erasure_eLpNorm_ge`
* `Papers.arxiv_2609_14359.deterministic_erasure_eLpNorm_eq_iff`
* `Papers.arxiv_2609_14359.uniform_erasure_robustness`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* Theorem 2.9: `IsBernoulliRV`, `randomErasureError`,
  `expected_randomErasureError_norm_sq`.
* Proposition 2.10: `erasedIntegralOp`, `retainedMass`,
  `deterministic_erasure_eLpNorm_ge`, `deterministic_erasure_eLpNorm_eq_iff`.
* Corollary 2.11: `uniform_erasure_robustness`.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Section 2.4A: Independent random erasures in `L^2(V, μ)` -/

section RandomErasures

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace V] {μ : Measure V}

/-- A real-valued random variable `ε : Ω → ℝ` on `(Ω, P)` is Bernoulli with parameter
`p ∈ [0, 1]` when `ε` is measurable, takes values in `{0, 1}` almost surely, and satisfies
`P.real {ω | ε ω = 1} = p`. -/
structure IsBernoulliRV (P : Measure Ω) (ε : Ω → ℝ) (p : ℝ) : Prop where
  measurable : Measurable ε
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  ae_zero_or_one : ∀ᵐ ω ∂P, ε ω = 0 ∨ ε ω = 1
  prob_one : P.real {ω | ε ω = 1} = p

@[simp]
lemma isBernoulliRV_iff {ε : Ω → ℝ} {p : ℝ} :
    IsBernoulliRV P ε p ↔
      Measurable ε ∧ 0 ≤ p ∧ p ≤ 1 ∧ (∀ᵐ ω ∂P, ε ω = 0 ∨ ε ω = 1) ∧
        P.real {ω | ε ω = 1} = p :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.le_one, h.ae_zero_or_one, h.prob_one⟩,
   fun ⟨hm, hp0, hp1, hae, h1⟩ ↦ ⟨hm, hp0, hp1, hae, h1⟩⟩

/-- For a Bernoulli random variable `ε` with parameter `p`, `P.real {ω | ε ω = 0} = 1 - p`. -/
theorem IsBernoulliRV.prob_zero [IsProbabilityMeasure P] {ε : Ω → ℝ} {p : ℝ}
    (h : IsBernoulliRV P ε p) : P.real {ω | ε ω = 0} = 1 - p := by
  have h1_meas : MeasurableSet {ω | ε ω = 1} := h.measurable (measurableSet_singleton 1)
  have hae_eq : ({ω | ε ω = 0} : Set Ω) =ᵐ[P] {ω | ε ω = 1}ᶜ := by
    refine h.ae_zero_or_one.mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, mem_compl_iff]
    rcases hω with h0 | h1 <;> simp [*]
  have hadd := integral_add_compl h1_meas (integrable_const (1 : ℝ) (μ := P))
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one, integral_const,
    measure_univ, ENNReal.toReal_one] at hadd
  rw [measureReal_congr hae_eq]
  have hp1 := h.prob_one
  simp only [Measure.real] at hadd hp1 ⊢
  linarith

/-- A Bernoulli random variable on a probability space is `P`-integrable. -/
theorem IsBernoulliRV.integrable [IsProbabilityMeasure P] {ε : Ω → ℝ} {p : ℝ}
    (h : IsBernoulliRV P ε p) : Integrable ε P := by
  refine Integrable.of_bound h.measurable.aestronglyMeasurable 1 ?_
  refine h.ae_zero_or_one.mono fun ω hω ↦ ?_
  rcases hω with h0 | h1 <;> simp [*]

/-- The expectation of a Bernoulli random variable with parameter `p` equals `p`. -/
theorem IsBernoulliRV.integral_eq {ε : Ω → ℝ} {p : ℝ}
    (h : IsBernoulliRV P ε p) : ∫ ω, ε ω ∂P = p := by
  have h1_meas : MeasurableSet {ω | ε ω = 1} := h.measurable (measurableSet_singleton 1)
  have hae : ε =ᵐ[P] ({ω | ε ω = 1}).indicator (fun _ ↦ (1 : ℝ)) := by
    refine h.ae_zero_or_one.mono fun ω hω ↦ ?_
    rcases hω with h0 | h1
    · have hnot : ω ∉ {ω | ε ω = 1} := by simp [h0]
      simp [h0, hnot]
    · have hmem : ω ∈ {ω | ε ω = 1} := h1
      simp [h1, hmem]
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) h1_meas, h.prob_one, smul_eq_mul,
    mul_one]

/-- The centered fluctuation `ε - p` of a Bernoulli random variable has mean zero. -/
theorem IsBernoulliRV.integral_sub_eq_zero [IsProbabilityMeasure P] {ε : Ω → ℝ} {p : ℝ}
    (h : IsBernoulliRV P ε p) : ∫ ω, (ε ω - p) ∂P = 0 := by
  rw [integral_sub h.integrable (integrable_const p), h.integral_eq, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

/-- The variance `𝔼[(ε - p)^2]` of a Bernoulli random variable with parameter `p` equals
`p * (1 - p)`. -/
theorem IsBernoulliRV.integral_sub_sq_eq [IsProbabilityMeasure P] {ε : Ω → ℝ} {p : ℝ}
    (h : IsBernoulliRV P ε p) : ∫ ω, (ε ω - p) ^ 2 ∂P = p * (1 - p) := by
  have hae : (fun ω ↦ (ε ω - p) ^ 2) =ᵐ[P] fun ω ↦ (1 - 2 * p) * ε ω + p ^ 2 := by
    refine h.ae_zero_or_one.mono fun ω hω ↦ ?_
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
      ring
  rw [integral_congr_ae hae, integral_add (h.integrable.const_mul _) (integrable_const _),
    integral_const_mul, h.integral_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The random erasure error `ℰ(ω) = ∑ j, (ε j ω * g j) • K j` in `L^2(V, μ)` associated with
erasure indicators `ε j`, coefficients `g j`, and kernel elements `K j ∈ L^2(V, μ)`. -/
@[expose] def randomErasureError {N : ℕ} (ε : Fin N → Ω → ℝ) (g : Fin N → ℝ)
    (K : Fin N → Lp ℝ 2 μ) (ω : Ω) : Lp ℝ 2 μ :=
  ∑ j : Fin N, (ε j ω * g j) • K j

omit [MeasurableSpace Ω] in
lemma randomErasureError_def {N : ℕ} (ε : Fin N → Ω → ℝ) (g : Fin N → ℝ)
    (K : Fin N → Lp ℝ 2 μ) :
    randomErasureError ε g K = fun ω ↦ ∑ j : Fin N, (ε j ω * g j) • K j :=
  rfl

omit [MeasurableSpace Ω] in
@[simp]
lemma randomErasureError_apply {N : ℕ} (ε : Fin N → Ω → ℝ) (g : Fin N → ℝ)
    (K : Fin N → Lp ℝ 2 μ) (ω : Ω) :
    randomErasureError ε g K ω = ∑ j : Fin N, (ε j ω * g j) • K j :=
  rfl

private lemma integrable_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact h1.add h2

private lemma integral_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
        integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_bernoulli_sub_mul [IsProbabilityMeasure P] {ε₁ ε₂ : Ω → ℝ} {p₁ p₂ : ℝ}
    (h₁ : IsBernoulliRV P ε₁ p₁) (h₂ : IsBernoulliRV P ε₂ p₂) :
    Integrable (fun ω ↦ (ε₁ ω - p₁) * (ε₂ ω - p₂)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (ε₁ ω - p₁) * (ε₂ ω - p₂)) P :=
    ((h₁.measurable.sub measurable_const).mul
      (h₂.measurable.sub measurable_const)).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((1 + |p₁|) * (1 + |p₂|)) ?_
  filter_upwards [h₁.ae_zero_or_one, h₂.ae_zero_or_one] with ω hω₁ hω₂
  have hb₁ : |ε₁ ω - p₁| ≤ 1 + |p₁| := by
    calc |ε₁ ω - p₁| ≤ |ε₁ ω| + |p₁| := abs_sub _ _
      _ ≤ 1 + |p₁| := by
          rcases hω₁ with h0 | h1 <;> simp [*]
  have hb₂ : |ε₂ ω - p₂| ≤ 1 + |p₂| := by
    calc |ε₂ ω - p₂| ≤ |ε₂ ω| + |p₂| := abs_sub _ _
      _ ≤ 1 + |p₂| := by
          rcases hω₂ with h0 | h1 <;> simp [*]
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hb₁ hb₂ (abs_nonneg _) (by positivity)

private lemma integral_bernoulli_sub_mul_eq_zero [IsProbabilityMeasure P] {ε₁ ε₂ : Ω → ℝ}
    {p₁ p₂ : ℝ} (hind : IndepFun ε₁ ε₂ P) (h₁ : IsBernoulliRV P ε₁ p₁)
    (h₂ : IsBernoulliRV P ε₂ p₂) :
    ∫ ω, (ε₁ ω - p₁) * (ε₂ ω - p₂) ∂P = 0 := by
  have hind' : IndepFun (fun ω ↦ ε₁ ω - p₁) (fun ω ↦ ε₂ ω - p₂) P :=
    hind.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hm₁ : AEStronglyMeasurable (fun ω ↦ ε₁ ω - p₁) P :=
    (h₁.measurable.sub measurable_const).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun ω ↦ ε₂ ω - p₂) P :=
    (h₂.measurable.sub measurable_const).aestronglyMeasurable
  rw [hind'.integral_fun_mul_eq_mul_integral hm₁ hm₂, h₁.integral_sub_eq_zero,
    h₂.integral_sub_eq_zero, mul_zero]

/-- **Random erasure error decomposition** (Theorem 2.9): for independent
Bernoulli erasure indicators `ε j` with `ℙ(ε j = 1) = p j`,
`𝔼[‖∑ j, ε j g j K j‖₂²] = ‖∑ j, p j g j K j‖₂² + ∑ j, p j (1 - p j) |g j|² ‖K j‖₂²`. -/
theorem expected_randomErasureError_norm_sq [IsProbabilityMeasure P] {N : ℕ}
    {ε : Fin N → Ω → ℝ} {p g : Fin N → ℝ} {K : Fin N → Lp ℝ 2 μ}
    (hIndep : iIndepFun ε P) (hBern : ∀ j : Fin N, IsBernoulliRV P (ε j) (p j)) :
    ∫ ω, ‖randomErasureError ε g K ω‖ ^ 2 ∂P =
      ‖∑ j : Fin N, (p j * g j) • K j‖ ^ 2 +
        ∑ j : Fin N, p j * (1 - p j) * g j ^ 2 * ‖K j‖ ^ 2 := by
  set ξ : Fin N → Ω → ℝ := fun j ω ↦ ε j ω - p j
  set u : Lp ℝ 2 μ := ∑ j : Fin N, (p j * g j) • K j
  set v : Ω → Lp ℝ 2 μ := fun ω ↦ ∑ j : Fin N, (ξ j ω * g j) • K j
  have hξ_int : ∀ j : Fin N, Integrable (ξ j) P :=
    fun j ↦ (hBern j).integrable.sub (integrable_const (p j))
  have herr_eq : ∀ ω : Ω, randomErasureError ε g K ω = u + v ω := by
    intro ω
    simp only [randomErasureError_apply, u, v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    congr 1
    dsimp only [ξ]
    ring
  have hnorm_expand : ∀ ω : Ω,
      ‖randomErasureError ε g K ω‖ ^ 2 = (‖u‖ ^ 2 + 2 * ⟪u, v ω⟫) + ‖v ω‖ ^ 2 := by
    intro ω
    rw [herr_eq ω, norm_add_sq_real]
  have hinner_eq : ∀ ω : Ω, ⟪u, v ω⟫ = ∑ j : Fin N, ξ j ω * (g j * ⟪u, K j⟫) := by
    intro ω
    dsimp only [v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, mul_assoc]
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪u, v ω⟫) P := by
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin N, ξ j ω * (g j * ⟪u, K j⟫)) P :=
      integrable_sum Finset.univ fun j _ ↦ (hξ_int j).mul_const _
    exact (hsum_int.congr (Eventually.of_forall fun ω ↦ (hinner_eq ω).symm)).const_mul 2
  have hinner_zero : ∫ ω, 2 * ⟪u, v ω⟫ ∂P = 0 := by
    rw [integral_const_mul]
    simp_rw [hinner_eq]
    rw [integral_sum Finset.univ fun j _ ↦ (hξ_int j).mul_const _]
    have hzero : ∑ j : Fin N, ∫ ω, ξ j ω * (g j * ⟪u, K j⟫) ∂P = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_mul_const, (hBern j).integral_sub_eq_zero, zero_mul]
    rw [hzero, mul_zero]
  have hv_sq_eq : ∀ ω : Ω,
      ‖v ω‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, (ξ i ω * ξ j ω) * (g i * g j * ⟪K i, K j⟫) := by
    intro ω
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := by
    have hsum_int : Integrable
        (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (ξ i ω * ξ j ω) * (g i * g j * ⟪K i, K j⟫)) P := by
      refine integrable_sum Finset.univ fun i _ ↦ ?_
      refine integrable_sum Finset.univ fun j _ ↦ ?_
      exact (integrable_bernoulli_sub_mul (hBern i) (hBern j)).mul_const _
    exact hsum_int.congr (Eventually.of_forall fun ω ↦ (hv_sq_eq ω).symm)
  have hv_sq_integral :
      ∫ ω, ‖v ω‖ ^ 2 ∂P = ∑ j : Fin N, p j * (1 - p j) * g j ^ 2 * ‖K j‖ ^ 2 := by
    simp_rw [hv_sq_eq]
    rw [integral_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦
      (integrable_bernoulli_sub_mul (hBern i) (hBern j)).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum Finset.univ fun j _ ↦
      (integrable_bernoulli_sub_mul (hBern i) (hBern j)).mul_const _]
    rw [Finset.sum_eq_single i]
    · rw [integral_mul_const]
      have hdiag : ∫ ω, ξ i ω * ξ i ω ∂P = p i * (1 - p i) := by
        simpa only [sq] using (hBern i).integral_sub_sq_eq
      rw [hdiag, real_inner_self_eq_norm_sq]
      ring
    · intro j _ hji
      rw [integral_mul_const,
        integral_bernoulli_sub_mul_eq_zero (hIndep.indepFun hji.symm) (hBern i) (hBern j),
        zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc ∫ ω, ‖randomErasureError ε g K ω‖ ^ 2 ∂P
      = ∫ ω, ((‖u‖ ^ 2 + 2 * ⟪u, v ω⟫) + ‖v ω‖ ^ 2) ∂P :=
          integral_congr_ae (Eventually.of_forall hnorm_expand)
    _ = (∫ ω, (‖u‖ ^ 2 + 2 * ⟪u, v ω⟫) ∂P) + ∫ ω, ‖v ω‖ ^ 2 ∂P :=
          integral_add ((integrable_const (‖u‖ ^ 2)).add hinner_int) hv_sq_int
    _ = ((∫ _ : Ω, ‖u‖ ^ 2 ∂P) + ∫ ω, 2 * ⟪u, v ω⟫ ∂P) + ∫ ω, ‖v ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const (‖u‖ ^ 2)) hinner_int]
    _ = ‖u‖ ^ 2 + ∑ j : Fin N, p j * (1 - p j) * g j ^ 2 * ‖K j‖ ^ 2 := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hinner_zero, add_zero,
            hv_sq_integral]

end RandomErasures

/-! ### Section 2.4B: Deterministic erasures and uniform robustness -/

section DeterministicErasures

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

/-- The post-erasure integral operator `T_Λ g(v) = ∫_{E \ Λ} K(v, e) g(e) dτ(e)` associated with
kernel `K : V → E → ℝ` and erased set `Λ ⊆ E`. -/
@[expose] def erasedIntegralOp (K : V → E → ℝ) (τ : Measure E) (Λ : Set E) (g : E → ℝ)
    (v : V) : ℝ :=
  ∫ e in Λᶜ, K v e * g e ∂τ

/-- The retained mass `s_Λ = ∫_{E \ Λ} g(e) dτ(e)` of `g` outside the erased set `Λ ⊆ E`. -/
@[expose] def retainedMass (τ : Measure E) (Λ : Set E) (g : E → ℝ) : ℝ :=
  ∫ e in Λᶜ, g e ∂τ

omit [MeasurableSpace V] in
lemma erasedIntegralOp_def (K : V → E → ℝ) (τ : Measure E) (Λ : Set E) (g : E → ℝ) :
    erasedIntegralOp K τ Λ g = fun v ↦ ∫ e in Λᶜ, K v e * g e ∂τ :=
  rfl

omit [MeasurableSpace V] in
@[simp]
lemma erasedIntegralOp_apply (K : V → E → ℝ) (τ : Measure E) (Λ : Set E) (g : E → ℝ) (v : V) :
    erasedIntegralOp K τ Λ g v = ∫ e in Λᶜ, K v e * g e ∂τ :=
  rfl

lemma retainedMass_def (τ : Measure E) (Λ : Set E) (g : E → ℝ) :
    retainedMass τ Λ g = ∫ e in Λᶜ, g e ∂τ :=
  rfl

omit [MeasurableSpace V] in
private lemma erasedIntegralOp_eq_generalizedDegree (K : V → E → ℝ) (τ : Measure E) (Λ : Set E)
    (g : E → ℝ) :
    erasedIntegralOp K τ Λ g = generalizedDegree K g (τ.restrict Λᶜ) :=
  rfl

omit [MeasurableSpace V] in
private lemma erasedIntegralOp_nonneg {K : V → E → ℝ} {τ : Measure E} {Λ : Set E} {g : E → ℝ}
    (hK_nonneg : ∀ v e, 0 ≤ K v e) (hg_nonneg : 0 ≤ᵐ[τ] g) (v : V) :
    0 ≤ erasedIntegralOp K τ Λ g v := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae hg_nonneg] with e he
  exact mul_nonneg (hK_nonneg v e) he

private lemma integrable_prod_erased {μ : Measure V} {τ : Measure E} [IsFiniteMeasure μ]
    [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {Λ : Set E}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hK_col : ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1) (hg_nonneg : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ) :
    Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod (τ.restrict Λᶜ)) := by
  have hmeas : AEStronglyMeasurable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod (τ.restrict Λᶜ)) :=
    hK_meas.aestronglyMeasurable.mul
      (hg_int.restrict.aemeasurable.comp_snd (μ := μ)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
  have hinner : ∀ᵐ e ∂τ.restrict Λᶜ,
      ∫⁻ v : V, ‖K v e * g e‖ₑ ∂μ ≤ ‖g e‖ₑ := by
    filter_upwards [ae_restrict_of_ae hK_col, ae_restrict_of_ae hg_nonneg] with e he_col _
    have hK_int : Integrable (fun v ↦ K v e) μ := by
      refine Integrable.of_integral_ne_zero ?_
      rw [he_col]
      exact one_ne_zero
    have hK_lint : ∫⁻ v : V, ‖K v e‖ₑ ∂μ = 1 := by
      have h := ofReal_integral_eq_lintegral_ofReal hK_int
        (Eventually.of_forall fun v ↦ hK_nonneg v e)
      rw [he_col, ENNReal.ofReal_one] at h
      simpa only [Real.eNorm_eq_ofReal (hK_nonneg _ e)] using h.symm
    calc ∫⁻ v : V, ‖K v e * g e‖ₑ ∂μ
        = ∫⁻ v : V, ‖K v e‖ₑ * ‖g e‖ₑ ∂μ := by
            refine lintegral_congr fun v ↦ ?_
            rw [eNorm_mul]
      _ = (∫⁻ v : V, ‖K v e‖ₑ ∂μ) * ‖g e‖ₑ := lintegral_mul_const' _ _ eNorm_ne_top
      _ = ‖g e‖ₑ := by rw [hK_lint, one_mul]
      _ ≤ ‖g e‖ₑ := le_rfl
  calc ∫⁻ e, (∫⁻ v : V, ‖K v e * g e‖ₑ ∂μ) ∂(τ.restrict Λᶜ)
      ≤ ∫⁻ e, ‖g e‖ₑ ∂(τ.restrict Λᶜ) := lintegral_mono_ae hinner
    _ ≤ ∫⁻ e, ‖g e‖ₑ ∂τ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ < ⊤ := hg_int.hasFiniteIntegral

private lemma integrable_prod_rpow_erased {μ : Measure V} {τ : Measure E} [IsFiniteMeasure μ]
    [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {Λ : Set E} {p : ℝ}
    (hp : 1 ≤ p) (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hg_nonneg : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ)
    (hMwt : Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod (τ.restrict Λᶜ)))
    (hMemLp : MemLp (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ) :
    Integrable (fun q : V × E ↦ (erasedIntegralOp K τ Λ g q.1) ^ (p - 1) * K q.1 q.2 * g q.2)
      (μ.prod (τ.restrict Λᶜ)) := by
  set δ := erasedIntegralOp K τ Λ g
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let δ₀ := hMemLp.aestronglyMeasurable.mk δ
  let g₀ := hg_int.aemeasurable.mk g
  have hδ₀_meas : Measurable δ₀ := hMemLp.aestronglyMeasurable.measurable_mk
  have hg₀_meas : Measurable g₀ := hg_int.aemeasurable.measurable_mk
  have hF₀_meas : Measurable (fun q : V × E ↦ (δ₀ q.1) ^ (p - 1) * K q.1 q.2 * g₀ q.2) :=
    (((hδ₀_meas.comp measurable_fst).pow_const (p - 1)).mul hK_meas).mul
      (hg₀_meas.comp measurable_snd)
  have hF_ae : (fun q : V × E ↦ (δ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) =ᵐ[μ.prod (τ.restrict Λᶜ)]
      fun q : V × E ↦ (δ₀ q.1) ^ (p - 1) * K q.1 q.2 * g₀ q.2 := by
    have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := τ.restrict Λᶜ)) hMemLp.aestronglyMeasurable.ae_eq_mk
    have h2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := τ.restrict Λᶜ)) (ae_restrict_of_ae hg_int.aemeasurable.ae_eq_mk)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq1, hq2]
  have hF_meas : AEStronglyMeasurable
      (fun q : V × E ↦ (δ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) (μ.prod (τ.restrict Λᶜ)) :=
    hF₀_meas.aestronglyMeasurable.congr hF_ae.symm
  refine ⟨hF_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm]
  have hslice : ∀ᵐ v ∂μ,
      (∫⁻ e, ‖(δ v) ^ (p - 1) * K v e * g e‖ₑ ∂(τ.restrict Λᶜ)) = ‖δ v‖ₑ ^ p := by
    filter_upwards [hMwt.prod_right_ae] with v hv_int
    have hδv_nonneg : 0 ≤ δ v := erasedIntegralOp_nonneg hK_nonneg hg_nonneg v
    have hδv_pow_nonneg : 0 ≤ (δ v) ^ (p - 1) := Real.rpow_nonneg hδv_nonneg _
    have hKg_nonneg : 0 ≤ᵐ[τ.restrict Λᶜ] fun e ↦ K v e * g e := by
      filter_upwards [ae_restrict_of_ae hg_nonneg] with e he
      exact mul_nonneg (hK_nonneg v e) he
    have hKg_lint : (∫⁻ e, ‖K v e * g e‖ₑ ∂(τ.restrict Λᶜ)) = ‖δ v‖ₑ := by
      have h := ofReal_integral_eq_lintegral_ofReal hv_int hKg_nonneg
      rw [← erasedIntegralOp_apply] at h
      calc ∫⁻ e, ‖K v e * g e‖ₑ ∂(τ.restrict Λᶜ)
          = ∫⁻ e, ENNReal.ofReal (K v e * g e) ∂(τ.restrict Λᶜ) := by
              refine lintegral_congr_ae (hKg_nonneg.mono fun e he ↦ ?_)
              dsimp only at he ⊢
              rw [Real.eNorm_eq_ofReal he]
        _ = ENNReal.ofReal (δ v) := h.symm
        _ = ‖δ v‖ₑ := (Real.eNorm_eq_ofReal hδv_nonneg).symm
    calc ∫⁻ e, ‖(δ v) ^ (p - 1) * K v e * g e‖ₑ ∂(τ.restrict Λᶜ)
        = ∫⁻ e, ‖(δ v) ^ (p - 1)‖ₑ * ‖K v e * g e‖ₑ ∂(τ.restrict Λᶜ) := by
            refine lintegral_congr fun e ↦ ?_
            rw [mul_assoc, eNorm_mul]
      _ = ‖(δ v) ^ (p - 1)‖ₑ * ∫⁻ e, ‖K v e * g e‖ₑ ∂(τ.restrict Λᶜ) :=
            lintegral_const_mul' _ _ eNorm_ne_top
      _ = ‖(δ v) ^ (p - 1)‖ₑ * ‖δ v‖ₑ := by rw [hKg_lint]
      _ = ENNReal.ofReal ((δ v) ^ (p - 1) * δ v) := by
            rw [Real.eNorm_eq_ofReal hδv_pow_nonneg, Real.eNorm_eq_ofReal hδv_nonneg,
              ← ENNReal.ofReal_mul hδv_pow_nonneg]
      _ = ENNReal.ofReal ((δ v) ^ p) := by
            congr 1
            rcases eq_or_lt_of_le hδv_nonneg with h0 | hpos
            · rw [← h0, mul_zero, Real.zero_rpow hp_pos.ne']
            · calc (δ v) ^ (p - 1) * δ v
                  = (δ v) ^ (p - 1) * (δ v) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (δ v) ^ ((p - 1) + 1) := (Real.rpow_add hpos _ _).symm
                _ = (δ v) ^ p := by ring_nf
      _ = ‖δ v‖ₑ ^ p := by
            rw [Real.eNorm_eq_ofReal hδv_nonneg, ENNReal.ofReal_rpow_of_nonneg hδv_nonneg hp_pos.le]
  rw [lintegral_congr_ae hslice]
  have hfin : eLpNorm δ (ENNReal.ofReal p) μ < ⊤ := hMemLp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hMemLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at hfin
  exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)).mp hfin

private lemma mul_rpow_sub_one_eqOn {p : ℝ} (hp : 1 ≤ p) :
    EqOn (fun t : ℝ ↦ t * t ^ (p - 1)) (fun t : ℝ ↦ t ^ p) (Ici 0) := by
  intro t ht
  dsimp only
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [zero_mul, Real.zero_rpow hp_pos.ne']
  · calc t * t ^ (p - 1)
        = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 1)) := (Real.rpow_add hpos _ _).symm
      _ = t ^ p := by ring_nf

private lemma convexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (convexOn_rpow hp).congr (mul_rpow_sub_one_eqOn hp).symm

private lemma strictConvexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (strictConvexOn_rpow hp).congr (mul_rpow_sub_one_eqOn hp.le).symm

private lemma toReal_eLpNorm_erased_eq {μ : Measure V} {τ : Measure E} {K : V → E → ℝ}
    {g : E → ℝ} {Λ : Set E} {p : ℝ} (hp : 1 ≤ p) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hg_nonneg : 0 ≤ᵐ[τ] g) (hMemLp : MemLp (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ) :
    (eLpNorm (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ).toReal =
      (∫ v, (erasedIntegralOp K τ Λ g v) ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hMemLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, one_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (erasedIntegralOp_nonneg hK_nonneg hg_nonneg v)]

private lemma lower_bound_rpow_eq {M s p : ℝ} (hM : 0 < M) (hs : 0 < s) (hp : 0 < p) :
    (M ^ ((1 : ℝ) / p - 1) * s) ^ p = s * (s / M) ^ (p - 1) := by
  have h1 : 0 ≤ M ^ ((1 : ℝ) / p - 1) := Real.rpow_nonneg hM.le _
  have h2 : 0 ≤ s := hs.le
  calc (M ^ ((1 : ℝ) / p - 1) * s) ^ p
      = (M ^ ((1 : ℝ) / p - 1)) ^ p * s ^ p := Real.mul_rpow h1 h2
    _ = M ^ (((1 : ℝ) / p - 1) * p) * s ^ p := by rw [← Real.rpow_mul hM.le]
    _ = M ^ (-(p - 1)) * s ^ p := by
          congr 2
          field_simp [hp.ne']
          ring
    _ = (M ^ (p - 1))⁻¹ * (s ^ (1 : ℝ) * s ^ (p - 1)) := by
          rw [Real.rpow_neg hM.le, ← Real.rpow_add hs]
          congr 2
          ring
    _ = s * (s ^ (p - 1) / M ^ (p - 1)) := by
          rw [Real.rpow_one]
          ring
    _ = s * (s / M) ^ (p - 1) := by rw [Real.div_rpow h2 hM.le]

/-- **Deterministic erasure `L^p` lower bound** (Proposition 2.10): for a
nonnegative measurable kernel `K` satisfying `∫ v, K v e dμ = 1` for `τ`-a.e. `e`, a nonnegative
integrable weight `g`, and an erased set `Λ : Set E` with positive retained mass
`s_Λ = ∫_{E \ Λ} g dτ > 0`, `‖T_Λ g‖_{L^p(V, μ)} ≥ μ(V)^{1/p - 1} s_Λ` for every `p ≥ 1`. -/
theorem deterministic_erasure_eLpNorm_ge {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {K : V → E → ℝ} {g : E → ℝ} {Λ : Set E} {p : ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hK_col : ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1) (hg_nonneg : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ)
    (hs : 0 < retainedMass τ Λ g) (hp : 1 ≤ p)
    (hMemLp : MemLp (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ) :
    (μ.real univ) ^ ((1 : ℝ) / p - 1) * retainedMass τ Λ g ≤
      (eLpNorm (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ).toReal := by
  set δ := erasedIntegralOp K τ Λ g
  set s := retainedMass τ Λ g
  set M := μ.real univ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hM_pos : 0 < M := measureReal_univ_pos (μ := μ)
  have hMwt := integrable_prod_erased (Λ := Λ) hK_meas hK_nonneg hK_col hg_nonneg hg_int
  have hφMwt := integrable_prod_rpow_erased hp hK_meas hK_nonneg hg_nonneg hg_int hMwt hMemLp
  have hcol' : ∀ᵐ e ∂τ.restrict Λᶜ, ∫ v, K v e ∂μ = 1 := ae_restrict_of_ae hK_col
  have hδI : ∀ᵐ v ∂μ, generalizedDegree K g (τ.restrict Λᶜ) v ∈ Ici (0 : ℝ) :=
    Eventually.of_forall fun v ↦ erasedIntegralOp_nonneg hK_nonneg hg_nonneg v
  have hjensen := measureSpace_jensen (convexOn_mul_rpow_sub_one hp) hs hMwt hcol' hδI hφMwt
  have havg : avgGeneralizedDegree K g μ (τ.restrict Λᶜ) = s / M := by
    rw [avgGeneralizedDegree_eq hMwt hcol', one_mul]
    rfl
  have hint_eq :
      ∫ q : V × E, (generalizedDegree K g (τ.restrict Λᶜ) q.1) ^ (p - 1) * K q.1 q.2 * g q.2
        ∂(μ.prod (τ.restrict Λᶜ)) = ∫ v, (δ v) ^ p ∂μ := by
    refine (integral_mul_generalizedDegree_eq (φ := fun t ↦ t ^ (p - 1)) hφMwt).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact mul_rpow_sub_one_eqOn hp (erasedIntegralOp_nonneg hK_nonneg hg_nonneg v)
  rw [havg, hint_eq, one_mul] at hjensen
  change (s / M) ^ (p - 1) ≤ s⁻¹ * ∫ v, (δ v) ^ p ∂μ at hjensen
  rw [le_inv_mul_iff₀ hs, ← lower_bound_rpow_eq hM_pos hs hp_pos] at hjensen
  rw [toReal_eLpNorm_erased_eq hp hK_nonneg hg_nonneg hMemLp]
  have hbase_nonneg : 0 ≤ M ^ ((1 : ℝ) / p - 1) * s :=
    mul_nonneg (Real.rpow_nonneg hM_pos.le _) hs.le
  calc M ^ ((1 : ℝ) / p - 1) * s
      = ((M ^ ((1 : ℝ) / p - 1) * s) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ (∫ v, (δ v) ^ p ∂μ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg _) hjensen (one_div_nonneg.mpr hp_pos.le)

/-- **Equality characterization in the deterministic erasure `L^p` lower bound**
(Proposition 2.10): for `p > 1`, equality holds in
`deterministic_erasure_eLpNorm_ge` if and only if `T_Λ g = s_Λ / μ(V)` `μ`-almost everywhere. -/
theorem deterministic_erasure_eLpNorm_eq_iff {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {K : V → E → ℝ} {g : E → ℝ} {Λ : Set E} {p : ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hK_col : ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1) (hg_nonneg : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ)
    (hs : 0 < retainedMass τ Λ g) (hp : 1 < p)
    (hMemLp : MemLp (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ) :
    ((eLpNorm (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ).toReal =
      (μ.real univ) ^ ((1 : ℝ) / p - 1) * retainedMass τ Λ g) ↔
      erasedIntegralOp K τ Λ g =ᵐ[μ] Function.const V (retainedMass τ Λ g / μ.real univ) := by
  set δ := erasedIntegralOp K τ Λ g
  set s := retainedMass τ Λ g
  set M := μ.real univ
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hM_pos : 0 < M := measureReal_univ_pos (μ := μ)
  have hMwt := integrable_prod_erased (Λ := Λ) hK_meas hK_nonneg hK_col hg_nonneg hg_int
  have hφMwt := integrable_prod_rpow_erased hp.le hK_meas hK_nonneg hg_nonneg hg_int hMwt hMemLp
  have hcol' : ∀ᵐ e ∂τ.restrict Λᶜ, ∫ v, K v e ∂μ = 1 := ae_restrict_of_ae hK_col
  have hδI : ∀ᵐ v ∂μ, generalizedDegree K g (τ.restrict Λᶜ) v ∈ Ici (0 : ℝ) :=
    Eventually.of_forall fun v ↦ erasedIntegralOp_nonneg hK_nonneg hg_nonneg v
  have hiff := strictConvexOn_measureSpace_jensen_eq_iff
    (strictConvexOn_mul_rpow_sub_one hp) hs hMwt hcol' hδI hφMwt
  have havg : avgGeneralizedDegree K g μ (τ.restrict Λᶜ) = s / M := by
    rw [avgGeneralizedDegree_eq hMwt hcol', one_mul]
    rfl
  have hint_eq :
      ∫ q : V × E, (generalizedDegree K g (τ.restrict Λᶜ) q.1) ^ (p - 1) * K q.1 q.2 * g q.2
        ∂(μ.prod (τ.restrict Λᶜ)) = ∫ v, (δ v) ^ p ∂μ := by
    refine (integral_mul_generalizedDegree_eq (φ := fun t ↦ t ^ (p - 1)) hφMwt).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact mul_rpow_sub_one_eqOn hp.le (erasedIntegralOp_nonneg hK_nonneg hg_nonneg v)
  rw [havg, hint_eq, one_mul] at hiff
  change s⁻¹ * ∫ v, (δ v) ^ p ∂μ = (s / M) ^ (p - 1) ↔ δ =ᵐ[μ] const V (s / M) at hiff
  rw [inv_mul_eq_iff_eq_mul₀ hs.ne', ← lower_bound_rpow_eq hM_pos hs hp_pos] at hiff
  rw [toReal_eLpNorm_erased_eq hp.le hK_nonneg hg_nonneg hMemLp]
  have hbase_nonneg : 0 ≤ M ^ ((1 : ℝ) / p - 1) * s :=
    mul_nonneg (Real.rpow_nonneg hM_pos.le _) hs.le
  have hint_nonneg : 0 ≤ ∫ v, (δ v) ^ p ∂μ := by
    refine integral_nonneg fun v ↦ ?_
    exact Real.rpow_nonneg (erasedIntegralOp_nonneg hK_nonneg hg_nonneg v) _
  have hpow_iff :
      ((∫ v, (δ v) ^ p ∂μ) ^ (1 / p) = M ^ ((1 : ℝ) / p - 1) * s) ↔
        ∫ v, (δ v) ^ p ∂μ = (M ^ ((1 : ℝ) / p - 1) * s) ^ p := by
    constructor
    · intro h
      have h' := congrArg (fun x : ℝ ↦ x ^ p) h
      rwa [← Real.rpow_mul hint_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h'
    · intro h
      rw [h, ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  exact hpow_iff.trans hiff

/-- **Uniform erasure robustness** (Corollary 2.11): if a family `ℰ`
of admissible erased subsets satisfies `∫_{E \ Λ} g dτ ≥ η ∫_E g dτ` for every `Λ ∈ ℰ` with
`η > 0` and `∫_E g dτ > 0`, then `‖T_Λ g‖_{L^p(V, μ)} ≥ η μ(V)^{1/p - 1} ‖g‖_{L^1(E, τ)}`
uniformly for all `p ≥ 1` and all `Λ ∈ ℰ`. -/
theorem uniform_erasure_robustness {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {K : V → E → ℝ} {g : E → ℝ} {ℰ : Set (Set E)} {η p : ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nonneg : ∀ v e, 0 ≤ K v e)
    (hK_col : ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1) (hg_nonneg : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ)
    (hg_pos : 0 < ∫ e, g e ∂τ) (hη_pos : 0 < η)
    (hℰ_mass : ∀ Λ ∈ ℰ, η * (∫ e, g e ∂τ) ≤ retainedMass τ Λ g)
    (hp : 1 ≤ p) (hMemLp : ∀ Λ ∈ ℰ, MemLp (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ)
    {Λ : Set E} (hΛ : Λ ∈ ℰ) :
    η * (μ.real univ) ^ ((1 : ℝ) / p - 1) * (eLpNorm g 1 τ).toReal ≤
      (eLpNorm (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ).toReal := by
  have hg_l1 : (eLpNorm g 1 τ).toReal = ∫ e, g e ∂τ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hg_int.aestronglyMeasurable]
    refine integral_congr_ae (hg_nonneg.mono fun e he ↦ ?_)
    exact Real.norm_of_nonneg he
  have hs : 0 < retainedMass τ Λ g :=
    lt_of_lt_of_le (mul_pos hη_pos hg_pos) (hℰ_mass Λ hΛ)
  have hge := deterministic_erasure_eLpNorm_ge hK_meas hK_nonneg hK_col hg_nonneg hg_int hs hp
    (hMemLp Λ hΛ)
  have hM_nonneg : 0 ≤ (μ.real univ) ^ ((1 : ℝ) / p - 1) :=
    Real.rpow_nonneg measureReal_nonneg _
  calc η * (μ.real univ) ^ ((1 : ℝ) / p - 1) * (eLpNorm g 1 τ).toReal
      = (μ.real univ) ^ ((1 : ℝ) / p - 1) * (η * ∫ e, g e ∂τ) := by
          rw [hg_l1]
          ring
    _ ≤ (μ.real univ) ^ ((1 : ℝ) / p - 1) * retainedMass τ Λ g :=
          mul_le_mul_of_nonneg_left (hℰ_mass Λ hΛ) hM_nonneg
    _ ≤ (eLpNorm (erasedIntegralOp K τ Λ g) (ENNReal.ofReal p) μ).toReal := hge

end DeterministicErasures

end

end

end Papers.arxiv_2609_14359
