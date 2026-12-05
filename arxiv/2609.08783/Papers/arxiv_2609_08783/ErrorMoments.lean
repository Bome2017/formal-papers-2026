module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_08783.ModelAndDesign
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Moment Identities for Linear and Quadratic Forms under Product Error Laws

Establishes lower-order integrability from fourth-moment control `ErrorMomentsAt`, exact mean,
variance, fourth-moment, and centered quadratic-form variance identities under product probability
measures `Measure.pi μ`, conditional MSE bounds for symmetric trace-one quadratic estimators, and
the exact conditional Gaussian MSE formula (`eq:quadratic-risk-simulation`).

## Main declarations

* `Papers.«arxiv-2609.08783».ErrorMomentsAt.integrable_pow`,
  `Papers.«arxiv-2609.08783».ErrorMomentsAt.integral_sq_sub_sq_le`: lower-moment integrability
  and variance-of-square bound from `∫ u⁴ ≤ M₄`.
* `Papers.«arxiv-2609.08783».integral_pi_linear_sq_eq`,
  `Papers.«arxiv-2609.08783».integral_pi_quadForm_eq_trace`,
  `Papers.«arxiv-2609.08783».integral_pi_quadForm_centered_sq`: exact first/second moments of
  linear and symmetric quadratic forms under independent centered errors.
* `Papers.«arxiv-2609.08783».integral_pi_linear_pow_four_le`: fourth-moment bound for linear
  contrasts `∑ a_i ε_i` (`m.tex:1533--1538`).
* `Papers.«arxiv-2609.08783».integral_pi_affine_quadForm_mse_le`: conditional MSE bound for
  symmetric trace-one affine quadratic estimators (`m.tex:1513--1542, 2474--2491`).
* `Papers.«arxiv-2609.08783».condMSE_quadraticForm_gaussian_eq`: exact Gaussian conditional MSE
  identity `E[(Yᵀ A Y - σ²)² | X] = (fᵀ A f)² + 2 σ⁴ tr(A²) + 4 σ² fᵀ A² f`
  (`eq:quadratic-risk-simulation`, `m.tex:818--824`).

## Source correspondence

* `m.tex`, Section 5.2 (`eq:quadratic-risk-simulation`, lines 817--824).
* `m.tex`, Appendix A.4 (`lem:cell-average-risk`, lines 1525--1542) and Appendix B.1
  (`lem:pe-conditional risk-new`, lines 2474--2492).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2609_08783

/-! ### 1. Lower-order integrability and square-moment control from `ErrorMomentsAt` -/

lemma ErrorMomentsAt.integrable_pow {d : ℕ} {M4 sigmaSq : ℝ}
    {Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ErrorMomentsAt M4 sigmaSq Q x)
    (hProb : IsProbabilityMeasure (Q x)) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun u : ℝ => u ^ k) (Q x) := by
  rw [ErrorMomentsAt_def] at hx
  have hdom : Integrable (fun u : ℝ => u ^ 4 + 1) (Q x) := hx.2.2.1.add (integrable_const 1)
  refine hdom.mono' (continuous_pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |u| 1 with hu | hu
  · have h1 : |u| ^ k ≤ (1 : ℝ) := pow_le_one₀ (abs_nonneg u) hu
    have h4 : 0 ≤ (u ^ 4 : ℝ) := by positivity
    change |u| ^ k ≤ u ^ 4 + 1
    linarith
  · have hpow : |u| ^ k ≤ |u| ^ 4 := pow_le_pow_right₀ hu.le hk
    have hu4 : |u| ^ 4 = u ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    change |u| ^ k ≤ u ^ 4 + 1
    linarith

lemma ErrorMomentsAt.integral_sq_sub_sq_le {d : ℕ} {M4 sigmaSq : ℝ}
    {Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ErrorMomentsAt M4 sigmaSq Q x)
    (hProb : IsProbabilityMeasure (Q x)) :
    ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(Q x) ≤ M4 := by
  have h2 := hx.integrable_pow hProb (by omega : 2 ≤ 4)
  rw [ErrorMomentsAt_def] at hx
  have h4 := hx.2.2.1
  have hsub : Integrable (fun u : ℝ => u ^ 4 - 2 * sigmaSq * u ^ 2) (Q x) :=
    h4.sub (h2.const_mul _)
  have hid : (fun u : ℝ => (u ^ 2 - sigmaSq) ^ 2) =
      (fun u : ℝ => (u ^ 4 - 2 * sigmaSq * u ^ 2) + sigmaSq ^ 2) := by
    ext u; ring
  rw [hid, integral_add hsub (integrable_const _),
    integral_sub h4 (h2.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul,
    hx.2.1]
  nlinarith [hx.2.2.2, sq_nonneg sigmaSq]

/-! ### 2. Linear and quadratic form moments on product error measures -/

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a t, f i x) =
          fun x => f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_pow_of_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun u : ℝ => u ^ 4) μ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun u : ℝ => u ^ k) μ := by
  have hdom : Integrable (fun u : ℝ => u ^ 4 + 1) μ := h4.add (integrable_const 1)
  refine hdom.mono' (continuous_pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |u| 1 with hu | hu
  · have h1 : |u| ^ k ≤ (1 : ℝ) := pow_le_one₀ (abs_nonneg u) hu
    have h0 : 0 ≤ (u ^ 4 : ℝ) := by positivity
    change |u| ^ k ≤ u ^ 4 + 1
    linarith
  · have hpow : |u| ^ k ≤ |u| ^ 4 := pow_le_pow_right₀ hu.le hk
    have hu4 : |u| ^ 4 = u ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    change |u| ^ k ≤ u ^ 4 + 1
    linarith

private lemma integrable_id_of_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun u : ℝ => u ^ 2) μ) :
    Integrable (fun u : ℝ => u) μ := by
  have hdom : Integrable (fun u : ℝ => u ^ 2 + 1) μ := h2.add (integrable_const 1)
  refine hdom.mono' measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs u, sq_nonneg (|u| - 1)]

private lemma pi_eval_integrable {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ℝ → ℝ} (i : Fin n) (hf : Integrable f (μ i)) :
    Integrable (fun ε : Fin n → ℝ => f (ε i)) (Measure.pi μ) :=
  (measurePreserving_eval μ i).integrable_comp_of_integrable hf

private lemma pi_eval_integral {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ℝ → ℝ} (i : Fin n) (hf : Measurable f) :
    ∫ ε : Fin n → ℝ, f (ε i) ∂(Measure.pi μ) = ∫ u, f u ∂(μ i) := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_eval μ i).map_eq]

private lemma pi_coord_mul_factor_indep {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T)
    {f : ℝ → ℝ} (hf : Measurable f) {H : (T → ℝ) → ℝ} (hH : Measurable H) :
    (fun ε : Fin n → ℝ => f (ε i)) ⟂ᵢ[Measure.pi μ]
      (fun ε : Fin n → ℝ => H (fun t : T => ε t)) := by
  have hind : iIndepFun (fun k (ε : Fin n → ℝ) => ε k) (Measure.pi μ) :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hfset := hind.indepFun_finset ({i} : Finset (Fin n)) T
    ((Finset.disjoint_singleton_left (a := i)).mpr hi) fun k => measurable_pi_apply k
  let φ₁ : (({i} : Finset (Fin n)) → ℝ) → ℝ :=
    fun v => f (v ⟨i, Finset.mem_singleton_self i⟩)
  have hφ₁ : Measurable φ₁ := hf.comp (measurable_pi_apply _)
  exact hfset.comp hφ₁ hH

private lemma pi_coord_mul_factor_eq_zero {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∫ u, f u ∂(μ i) = 0)
    {H : (T → ℝ) → ℝ} (hH : Measurable H) :
    ∫ ε : Fin n → ℝ, f (ε i) * H (fun t : T => ε t) ∂(Measure.pi μ) = 0 := by
  have hind := pi_coord_mul_factor_indep μ hi hf hH
  have h1 : AEStronglyMeasurable (fun ε : Fin n → ℝ => f (ε i)) (Measure.pi μ) :=
    (hf.comp (measurable_pi_apply i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ε : Fin n → ℝ => H (fun t : T => ε t)) (Measure.pi μ) :=
    (hH.comp (measurable_pi_iff.mpr fun t => measurable_pi_apply t.1)).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral h1 h2, pi_eval_integral i hf, hf0, zero_mul]

private lemma pi_coord_mul_factor_eq_mul {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T)
    {f : ℝ → ℝ} (hf : Measurable f) {H : (T → ℝ) → ℝ} (hH : Measurable H) :
    ∫ ε : Fin n → ℝ, f (ε i) * H (fun t : T => ε t) ∂(Measure.pi μ) =
      (∫ u, f u ∂(μ i)) * ∫ ε : Fin n → ℝ, H (fun t : T => ε t) ∂(Measure.pi μ) := by
  have hind := pi_coord_mul_factor_indep μ hi hf hH
  have h1 : AEStronglyMeasurable (fun ε : Fin n → ℝ => f (ε i)) (Measure.pi μ) :=
    (hf.comp (measurable_pi_apply i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ε : Fin n → ℝ => H (fun t : T => ε t)) (Measure.pi μ) :=
    (hH.comp (measurable_pi_iff.mpr fun t => measurable_pi_apply t.1)).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral h1 h2, pi_eval_integral i hf]

private lemma pi_coord_mul_factor_integrable {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_int : Integrable f (μ i))
    {H : (T → ℝ) → ℝ} (hH : Measurable H)
    (hH_int : Integrable (fun ε : Fin n → ℝ => H (fun t : T => ε t)) (Measure.pi μ)) :
    Integrable (fun ε : Fin n → ℝ => f (ε i) * H (fun t : T => ε t)) (Measure.pi μ) :=
  (pi_coord_mul_factor_indep μ hi hf hH).integrable_mul (pi_eval_integrable i hf_int) hH_int

lemma integrable_pi_linear {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h1 : ∀ i, Integrable (fun u : ℝ => u) (μ i)) (a : Fin n → ℝ) :
    Integrable (fun ε : Fin n → ℝ => ∑ i, a i * ε i) (Measure.pi μ) :=
  integrable_finset_sum' _ fun i _ => (pi_eval_integrable i (h1 i)).const_mul _

lemma integral_pi_linear_eq_zero {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)]
    (h1 : ∀ i, Integrable (fun u : ℝ => u) (μ i)) (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (a : Fin n → ℝ) :
    ∫ ε : Fin n → ℝ, (∑ i, a i * ε i) ∂(Measure.pi μ) = 0 := by
  rw [integral_finsetSum _ fun i _ => (pi_eval_integrable i (h1 i)).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, pi_eval_integral (f := fun u : ℝ => u) i measurable_id, h0 i, mul_zero]

lemma integrable_pi_prod_pair {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i)) (i j : Fin n) :
    Integrable (fun ε : Fin n → ℝ => ε i * ε j) (Measure.pi μ) := by
  by_cases hij : i = j
  · subst hij
    simpa [sq] using pi_eval_integrable i (h2 i)
  · have h1 : ∀ k, Integrable (fun u : ℝ => u) (μ k) := fun k => integrable_id_of_sq (h2 k)
    have hH : Integrable (fun ε : Fin n → ℝ => (fun t : ({j} : Finset (Fin n)) => ε t)
        ⟨j, Finset.mem_singleton_self j⟩) (Measure.pi μ) := pi_eval_integrable j (h1 j)
    exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr hij) measurable_id (h1 i)
      (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩) hH

lemma integral_pi_linear_sq_eq {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {sigmaSq : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i))
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (a : Fin n → ℝ) :
    ∫ ε : Fin n → ℝ, (∑ i, a i * ε i) ^ 2 ∂(Measure.pi μ) = sigmaSq * ∑ i, a i ^ 2 := by
  have hsum : (fun ε : Fin n → ℝ => (∑ i, a i * ε i) ^ 2) =
      fun ε => ∑ i, ∑ j, (a i * a j) * (ε i * ε j) := by
    ext ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, integral_finsetSum _ fun i _ => integrable_finset_sum' _ fun j _ =>
    (integrable_pi_prod_pair h2 i j).const_mul _]
  calc
    ∑ i, ∫ ε : Fin n → ℝ, (∑ j, (a i * a j) * (ε i * ε j)) ∂(Measure.pi μ)
        = ∑ i, ∑ j, (a i * a j) * ∫ ε : Fin n → ℝ, ε i * ε j ∂(Measure.pi μ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => (integrable_pi_prod_pair h2 i j).const_mul _]
          simp [integral_const_mul]
    _ = ∑ i, (a i) ^ 2 * sigmaSq := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [← sq]
            rw [pi_eval_integral (f := fun u : ℝ => u ^ 2) i (measurable_id.pow_const 2), hm2 i]
          · intro j _ hji
            have hz := pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) (μ := μ) (i := i)
              (T := {j}) (Finset.notMem_singleton.mpr (Ne.symm hji)) measurable_id (h0 i)
              (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
            change a i * a j * ∫ ε : Fin n → ℝ, ε i * ((fun t : ({j} : Finset (Fin n)) => ε t)
              ⟨j, Finset.mem_singleton_self j⟩) ∂(Measure.pi μ) = 0
            rw [hz, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = sigmaSq * ∑ i, a i ^ 2 := by rw [← Finset.sum_mul, mul_comm]

lemma integrable_pi_quadForm {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ε : Fin n → ℝ => ∑ i, ∑ j, A i j * ε i * ε j) (Measure.pi μ) := by
  refine integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => ?_
  simpa [mul_assoc] using (integrable_pi_prod_pair h2 i j).const_mul (A i j)

lemma integral_pi_quadForm_eq_trace {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i))
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ε : Fin n → ℝ, (∑ i, ∑ j, A i j * ε i * ε j) ∂(Measure.pi μ) = sigmaSq * A.trace := by
  rw [integral_finsetSum _ fun i _ => integrable_finset_sum' _ fun j _ => by
    simpa [mul_assoc] using (integrable_pi_prod_pair h2 i j).const_mul (A i j)]
  simp only [Matrix.trace, Matrix.diag_apply]
  calc
    ∑ i, ∫ ε : Fin n → ℝ, (∑ j, A i j * ε i * ε j) ∂(Measure.pi μ)
        = ∑ i, ∑ j, A i j * ∫ ε : Fin n → ℝ, ε i * ε j ∂(Measure.pi μ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => by
            simpa [mul_assoc] using (integrable_pi_prod_pair h2 i j).const_mul (A i j)]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [mul_assoc, integral_const_mul]
    _ = ∑ i, A i i * sigmaSq := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [← sq]
            rw [pi_eval_integral (f := fun u : ℝ => u ^ 2) i (measurable_id.pow_const 2), hm2 i]
          · intro j _ hji
            have hz := pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) (μ := μ) (i := i)
              (T := {j}) (Finset.notMem_singleton.mpr (Ne.symm hji)) measurable_id (h0 i)
              (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
            change A i j * ∫ ε : Fin n → ℝ, ε i * ((fun t : ({j} : Finset (Fin n)) => ε t)
              ⟨j, Finset.mem_singleton_self j⟩) ∂(Measure.pi μ) = 0
            rw [hz, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = sigmaSq * ∑ i, A i i := by rw [← Finset.sum_mul, mul_comm]

/-! ### 3. Centered quadratic-form variance and linear fourth-moment bounds -/

private def centeredPairTerm {n : ℕ} (sigmaSq : ℝ) (i j : Fin n) (ε : Fin n → ℝ) : ℝ :=
  if i = j then ε i ^ 2 - sigmaSq else ε i * ε j

private lemma quadForm_sub_trace_eq_sum_centeredPairTerm {n : ℕ} (sigmaSq : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace =
      ∑ i, ∑ j, A i j * centeredPairTerm sigmaSq i j ε := by
  have hinner : ∀ i : Fin n,
      (∑ j, A i j * centeredPairTerm sigmaSq i j ε) =
        (∑ j, A i j * ε i * ε j) - A i i * sigmaSq := by
    intro i
    have hpt : (fun j => A i j * centeredPairTerm sigmaSq i j ε) =
        fun j => (A i j * ε i * ε j) - (if j = i then A i i * sigmaSq else 0) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [centeredPairTerm]; ring
      · have hij : i ≠ j := Ne.symm hji
        simp [centeredPairTerm, hij, hji, mul_assoc]
    rw [hpt, Finset.sum_sub_distrib]
    simp
  simp only [hinner, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply, Finset.sum_mul,
    mul_comm sigmaSq]

private lemma memLp_centeredPairTerm {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (sigmaSq : ℝ) (i j : Fin n) :
    MemLp (centeredPairTerm sigmaSq i j) 2 (Measure.pi μ) := by
  have h2 : ∀ r, Integrable (fun u : ℝ => u ^ 2) (μ r) := fun r =>
    integrable_pow_of_four (h4 r) (by omega)
  by_cases hij : i = j
  · subst hij
    have hsub : (centeredPairTerm sigmaSq i i) = fun ε => ε i ^ 2 - sigmaSq := by
      ext ε; simp [centeredPairTerm]
    rw [hsub]
    refine MemLp.sub ?_ (memLp_const sigmaSq)
    rw [memLp_two_iff_integrable_sq
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable]
    have hpow4 : (fun ε : Fin n → ℝ => (ε i ^ 2) ^ 2) = fun ε => ε i ^ 4 := by ext ε; ring
    rw [hpow4]
    exact pi_eval_integrable i (h4 i)
  · have hsub : (centeredPairTerm sigmaSq i j) = fun ε => ε i * ε j := by
      ext ε; simp [centeredPairTerm, hij]
    rw [hsub, memLp_two_iff_integrable_sq
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    have hsq : (fun ε : Fin n → ℝ => (ε i * ε j) ^ 2) =
        fun ε => ε i ^ 2 * ((fun t : ({j} : Finset (Fin n)) => ε t)
          ⟨j, Finset.mem_singleton_self j⟩) ^ 2 := by
      ext ε; ring
    rw [hsq]
    have hH : Integrable (fun ε : Fin n → ℝ =>
        ((fun t : ({j} : Finset (Fin n)) => ε t) ⟨j, Finset.mem_singleton_self j⟩) ^ 2)
        (Measure.pi μ) := pi_eval_integrable j (h2 j)
    exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr hij)
      (measurable_id.pow_const 2) (h2 i)
      ((measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩).pow_const 2) hH

private lemma integrable_centeredPairTerm_mul {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (sigmaSq : ℝ) (i j k l : Fin n) :
    Integrable (fun ε : Fin n → ℝ =>
      centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq k l ε) (Measure.pi μ) :=
  (memLp_centeredPairTerm h4 sigmaSq i j).integrable_mul
    (memLp_centeredPairTerm h4 sigmaSq k l)

private lemma centeredPairTerm_as_factor {n : ℕ} (sigmaSq : ℝ) (k l : Fin n) :
    ∃ H : (({k, l} : Finset (Fin n)) → ℝ) → ℝ, Measurable H ∧
      ∀ ε : Fin n → ℝ, centeredPairTerm sigmaSq k l ε = H (fun t => ε t.1) := by
  refine ⟨fun v => if k = l then v ⟨k, Finset.mem_insert_self _ _⟩ ^ 2 - sigmaSq
    else v ⟨k, Finset.mem_insert_self _ _⟩ *
      v ⟨l, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
    ?_, fun ε => ?_⟩
  · by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte]
      exact ((measurable_pi_apply _).pow_const 2).sub_const _
    · simp only [hkl, ↓reduceIte]
      exact (measurable_pi_apply _).mul (measurable_pi_apply _)
  · simp [centeredPairTerm]

private lemma integral_centeredPairTerm_mul_of_ne_pair {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i))
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq)
    {i j k l : Fin n} (hne : ({i, j} : Finset (Fin n)) ≠ {k, l}) :
    ∫ ε : Fin n → ℝ, centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq k l ε
      ∂(Measure.pi μ) = 0 := by
  have h1 : ∀ {a b c d : Fin n},
      (∃ p ∈ ({a, b} : Finset (Fin n)), p ∉ ({c, d} : Finset (Fin n))) →
      ∫ ε : Fin n → ℝ, centeredPairTerm sigmaSq a b ε * centeredPairTerm sigmaSq c d ε
        ∂(Measure.pi μ) = 0 := by
    intro a b c d ⟨p, hp_in, hp_out⟩
    obtain ⟨H, hH_m, hH_eq⟩ := centeredPairTerm_as_factor sigmaSq c d
    by_cases hab : a = b
    · subst hab
      have hpa : p = a := by simpa using hp_in
      subst hpa
      have hsub : (fun ε : Fin n → ℝ =>
          centeredPairTerm sigmaSq p p ε * centeredPairTerm sigmaSq c d ε) =
          fun ε => (ε p ^ 2 - sigmaSq) * H (fun t => ε t.1) := by
        ext ε; rw [← hH_eq ε]; simp [centeredPairTerm]
      rw [hsub]
      refine pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u ^ 2 - sigmaSq)
        hp_out ((measurable_id.pow_const 2).sub_const sigmaSq) ?_ hH_m
      rw [integral_sub (h2 p) (integrable_const sigmaSq), integral_const, probReal_univ, one_smul,
        hm2 p, sub_self]
    · rcases Finset.mem_insert.mp hp_in with rfl | hp_b
      · have hp_not : p ∉ insert b ({c, d} : Finset (Fin n)) := by
          simp [hab, hp_out]
        let G : (↥(insert b ({c, d} : Finset (Fin n))) → ℝ) → ℝ := fun v =>
          v ⟨b, Finset.mem_insert_self _ _⟩ *
            H (fun t => v ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
        have hG : Measurable G := (measurable_pi_apply _).mul
          (hH_m.comp (measurable_pi_iff.mpr fun t => measurable_pi_apply _))
        have hsub : (fun ε : Fin n → ℝ =>
            centeredPairTerm sigmaSq p b ε * centeredPairTerm sigmaSq c d ε) =
            fun ε => ε p * G (fun t => ε t.1) := by
          ext ε; dsimp only [G]; rw [← hH_eq ε]; simp [centeredPairTerm, hab, mul_assoc]
        rw [hsub]
        exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) hp_not measurable_id (h0 p) hG
      · have hpb : p = b := Finset.mem_singleton.mp hp_b
        subst hpb
        have hp_not : p ∉ insert a ({c, d} : Finset (Fin n)) := by
          simp [Ne.symm hab, hp_out]
        let G : (↥(insert a ({c, d} : Finset (Fin n))) → ℝ) → ℝ := fun v =>
          v ⟨a, Finset.mem_insert_self _ _⟩ *
            H (fun t => v ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
        have hG : Measurable G := (measurable_pi_apply _).mul
          (hH_m.comp (measurable_pi_iff.mpr fun t => measurable_pi_apply _))
        have hsub : (fun ε : Fin n → ℝ =>
            centeredPairTerm sigmaSq a p ε * centeredPairTerm sigmaSq c d ε) =
            fun ε => ε p * G (fun t => ε t.1) := by
          ext ε; dsimp only [G]; rw [← hH_eq ε]; simp only [centeredPairTerm, hab, ↓reduceIte]; ring
        rw [hsub]
        exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) hp_not measurable_id (h0 p) hG
  by_contra hnz
  have h1' : ({i, j} : Finset (Fin n)) ⊆ {k, l} := fun p hp => by
    by_contra hp'
    exact hnz (h1 ⟨p, hp, hp'⟩)
  have h2' : ({k, l} : Finset (Fin n)) ⊆ {i, j} := fun p hp => by
    by_contra hp'
    have hs : (fun ε : Fin n → ℝ =>
        centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq k l ε) =
        fun ε => centeredPairTerm sigmaSq k l ε * centeredPairTerm sigmaSq i j ε := by
      ext ε; ring
    rw [hs] at hnz
    exact hnz (h1 ⟨p, hp, hp'⟩)
  exact hne (Finset.Subset.antisymm h1' h2')

/-- Exact variance of a symmetric centered quadratic form under independent zero-mean errors with
common variance `σ²` and finite fourth moments (`m.tex:2476--2480`). -/
theorem integral_pi_quadForm_centered_sq {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∫ ε : Fin n → ℝ, ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace) ^ 2 ∂(Measure.pi μ) =
      (∑ i, A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i)) +
        2 * sigmaSq ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
  have h2 : ∀ r, Integrable (fun u : ℝ => u ^ 2) (μ r) := fun r =>
    integrable_pow_of_four (h4 r) (by omega)
  have hrew : (fun ε : Fin n → ℝ => ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace) ^ 2) =
      fun ε => ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (A p.1 p.2 * A q.1 q.2) *
          (centeredPairTerm sigmaSq p.1 p.2 ε * centeredPairTerm sigmaSq q.1 q.2 ε) := by
    ext ε
    rw [quadForm_sub_trace_eq_sum_centeredPairTerm, sq,
      ← Fintype.sum_prod_type' (fun i j => A i j * centeredPairTerm sigmaSq i j ε),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hrew, integral_finsetSum _ fun p _ => integrable_finset_sum' _ fun q _ =>
    (integrable_centeredPairTerm_mul h4 sigmaSq p.1 p.2 q.1 q.2).const_mul _]
  have hinner : ∀ p : Fin n × Fin n,
      (∫ ε : Fin n → ℝ, (∑ q : Fin n × Fin n, (A p.1 p.2 * A q.1 q.2) *
        (centeredPairTerm sigmaSq p.1 p.2 ε * centeredPairTerm sigmaSq q.1 q.2 ε))
        ∂(Measure.pi μ)) =
      if p.1 = p.2 then A p.1 p.1 ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ p.1)
      else 2 * sigmaSq ^ 2 * A p.1 p.2 ^ 2 := by
    intro ⟨i, j⟩
    rw [integral_finsetSum _ fun q _ =>
      (integrable_centeredPairTerm_mul h4 sigmaSq i j q.1 q.2).const_mul _]
    simp only [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (i, i)]
      · have hsq : (fun ε : Fin n → ℝ =>
            centeredPairTerm sigmaSq i i ε * centeredPairTerm sigmaSq i i ε) =
            fun ε => (ε i ^ 2 - sigmaSq) ^ 2 := by
          ext ε; simp [centeredPairTerm, sq]
        rw [hsq, pi_eval_integral (f := fun u : ℝ => (u ^ 2 - sigmaSq) ^ 2) i
          ((measurable_id.pow_const 2).sub_const sigmaSq |>.pow_const 2)]
        ring
      · intro ⟨k, l⟩ _ hkl
        have hne : ({i, i} : Finset (Fin n)) ≠ {k, l} := by
          intro h
          apply hkl
          have hk : k ∈ ({i} : Finset (Fin n)) := by
            rw [show ({i} : Finset (Fin n)) = {i, i} from by simp, h]
            exact Finset.mem_insert_self _ _
          have hl : l ∈ ({i} : Finset (Fin n)) := by
            rw [show ({i} : Finset (Fin n)) = {i, i} from by simp, h]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [Finset.mem_singleton] at hk hl
          ext <;> simp [hk, hl]
        rw [integral_centeredPairTerm_mul_of_ne_pair h0 h2 hm2 hne, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · simp only [hij, ↓reduceIte]
      have hsub_zero : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)),
          q ∉ ({(i, j), (j, i)} : Finset (Fin n × Fin n)) →
          A i j * A q.1 q.2 * ∫ ε : Fin n → ℝ,
            centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq q.1 q.2 ε
              ∂(Measure.pi μ) = 0 := by
        intro ⟨k, l⟩ _ hnot
        have hne : ({i, j} : Finset (Fin n)) ≠ {k, l} := by
          intro heq
          apply hnot
          have hk_mem : k = i ∨ k = j := by
            have hk : k ∈ ({i, j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
            simpa using hk
          have hl_mem : l = i ∨ l = j := by
            have hl : l ∈ ({i, j} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simpa using hl
          rcases hk_mem with hki | hkj <;> rcases hl_mem with hli | hlj
          · have hj_in : j ∈ ({k, l} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [hki, hli, Finset.mem_insert, Finset.mem_singleton, or_self] at hj_in
            exact absurd hj_in.symm hij
          · simp [hki, hlj]
          · simp [hkj, hli]
          · have hi_in : i ∈ ({k, l} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_self _ _
            simp only [hkj, hlj, Finset.mem_insert, Finset.mem_singleton, or_self] at hi_in
            exact absurd hi_in hij
        rw [integral_centeredPairTerm_mul_of_ne_pair h0 h2 hm2 hne, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({(i, j), (j, i)} : Finset (Fin n × Fin n)))
        hsub_zero]
      have hne_pair : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
      rw [Finset.sum_pair hne_pair]
      have hint_ij : ∫ ε : Fin n → ℝ,
          centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq i j ε
            ∂(Measure.pi μ) = sigmaSq ^ 2 := by
        have hsq : (fun ε : Fin n → ℝ =>
            centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq i j ε) =
            fun ε => ε i ^ 2 * (fun t : ({j} : Finset (Fin n)) => ε t)
              ⟨j, Finset.mem_singleton_self j⟩ ^ 2 := by
          ext ε; simp only [centeredPairTerm, hij, ↓reduceIte]; ring
        rw [hsq, pi_coord_mul_factor_eq_mul (f := fun u : ℝ => u ^ 2)
          (Finset.notMem_singleton.mpr hij) (measurable_id.pow_const 2)
          ((measurable_pi_apply _).pow_const 2), hm2 i]
        have heq_j : ∫ ε : Fin n → ℝ,
            (fun t : ({j} : Finset (Fin n)) => ε t) ⟨j, Finset.mem_singleton_self j⟩ ^ 2
              ∂(Measure.pi μ) = sigmaSq := by
          simpa using (pi_eval_integral (f := fun u : ℝ => u ^ 2) j
            (measurable_id.pow_const 2)).trans (hm2 j)
        rw [heq_j, sq]
      have hint_ji : ∫ ε : Fin n → ℝ,
          centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq j i ε
            ∂(Measure.pi μ) = sigmaSq ^ 2 := by
        have hsym : (fun ε : Fin n → ℝ =>
            centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq j i ε) =
            fun ε => centeredPairTerm sigmaSq i j ε * centeredPairTerm sigmaSq i j ε := by
          ext ε; simp only [centeredPairTerm, hij, Ne.symm hij, ↓reduceIte]; ring
        rw [hsym, hint_ij]
      have hAsym : A j i = A i j := hA.apply i j
      rw [hint_ij, hint_ji, hAsym]
      ring
  calc
    ∑ p : Fin n × Fin n, ∫ ε : Fin n → ℝ, (∑ q : Fin n × Fin n, (A p.1 p.2 * A q.1 q.2) *
        (centeredPairTerm sigmaSq p.1 p.2 ε * centeredPairTerm sigmaSq q.1 q.2 ε))
        ∂(Measure.pi μ)
        = ∑ p : Fin n × Fin n,
            if p.1 = p.2 then A p.1 p.1 ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ p.1)
            else 2 * sigmaSq ^ 2 * A p.1 p.2 ^ 2 :=
          Finset.sum_congr rfl fun p _ => hinner p
    _ = ∑ i, ∑ j,
            if i = j then A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i)
            else 2 * sigmaSq ^ 2 * A i j ^ 2 := Fintype.sum_prod_type _
    _ = ∑ i, ((if i = i then A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i)
            else 2 * sigmaSq ^ 2 * A i i ^ 2) +
            ∑ j ∈ Finset.univ.erase i,
              if i = j then A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i)
              else 2 * sigmaSq ^ 2 * A i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    _ = ∑ i, (A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i) +
            ∑ j ∈ Finset.univ.erase i, 2 * sigmaSq ^ 2 * A i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
    _ = (∑ i, A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i)) +
          2 * sigmaSq ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma sum_sq_eq_trace_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (∑ i, ∑ j, A i j ^ 2) = (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.apply j i, sq]

lemma integral_pi_quadForm_centered_sq_le {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq M4 : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (hsq4 : ∀ i, ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i) ≤ M4) (hM4_nn : 0 ≤ M4)
    (hsig4 : sigmaSq ^ 2 ≤ M4) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∫ ε : Fin n → ℝ, ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace) ^ 2 ∂(Measure.pi μ) ≤
      2 * M4 * (A * A).trace := by
  rw [integral_pi_quadForm_centered_sq h0 hm2 h4 hA, ← sum_sq_eq_trace_mul_self hA]
  have hsplit : (∑ i, ∑ j, A i j ^ 2) =
      (∑ i, A i i ^ 2) + ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsplit]
  have hdiag : ∑ i, A i i ^ 2 * ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i) ≤ (2 * M4) * ∑ i, A i i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i) ≤ 2 * M4 := (hsq4 i).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hoff : 2 * sigmaSq ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 ≤
      2 * M4 * ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  linarith

private lemma four_tuple_decomposition {n : ℕ} (i j k l : Fin n) :
    (i = j ∧ j = k ∧ k = l) ∨
    (i = j ∧ k = l ∧ i ≠ k) ∨
    (i = k ∧ j = l ∧ i ≠ j) ∨
    (i = l ∧ j = k ∧ i ≠ j) ∨
    (i ∉ ({j, k, l} : Finset (Fin n)) ∨ j ∉ ({i, k, l} : Finset (Fin n)) ∨
      k ∉ ({i, j, l} : Finset (Fin n)) ∨ l ∉ ({i, j, k} : Finset (Fin n))) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik; exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, hik⟩)
    · by_cases hik : i = k
      · subst hik
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by simp [Ne.symm hkl])))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simp [Ne.symm hik, hkl])))))))
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hij⟩))
      · by_cases hil : i = l
        · subst hil
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Ne.symm hij]))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (by simp [Ne.symm hil, Ne.symm hjl])))))))
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hij⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Ne.symm hij, hjk]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hij, hik, hil])))))

/-- Exact fourth moment of a linear combination of independent centered errors, and its
`≤ (M4 + 3 σ⁴) (∑ aᵢ²)²` upper bound (`m.tex:1533--1538`). -/
theorem integral_pi_linear_pow_four_le {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq M4 : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (hm4 : ∀ i, ∫ u, u ^ 4 ∂(μ i) ≤ M4) (hM4_nn : 0 ≤ M4) (a : Fin n → ℝ) :
    ∫ ε : Fin n → ℝ, (∑ i, a i * ε i) ^ 4 ∂(Measure.pi μ) ≤
      (M4 + 3 * sigmaSq ^ 2) * (∑ i, a i ^ 2) ^ 2 := by
  have h2 : ∀ r, Integrable (fun u : ℝ => u ^ 2) (μ r) := fun r =>
    integrable_pow_of_four (h4 r) (by omega)
  have hint_term : ∀ p q r s : Fin n,
      Integrable (fun ε : Fin n → ℝ => ε p * ε q * ε r * ε s) (Measure.pi μ) := by
    intro p q r s
    have hpair : ∀ u v : Fin n, MemLp (fun ε : Fin n → ℝ => ε u * ε v) 2 (Measure.pi μ) := by
      intro u v
      rw [memLp_two_iff_integrable_sq
        ((measurable_pi_apply u).mul (measurable_pi_apply v)).aestronglyMeasurable]
      by_cases huv : u = v
      · subst huv
        have heq : (fun ε : Fin n → ℝ => (ε u * ε u) ^ 2) = fun ε => ε u ^ 4 := by ext ε; ring
        rw [heq]; exact pi_eval_integrable u (h4 u)
      · have hsq : (fun ε : Fin n → ℝ => (ε u * ε v) ^ 2) =
            fun ε => ε u ^ 2 * ((fun t : ({v} : Finset (Fin n)) => ε t)
              ⟨v, Finset.mem_singleton_self v⟩) ^ 2 := by ext ε; ring
        rw [hsq]
        exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr huv)
          (measurable_id.pow_const 2) (h2 u) ((measurable_pi_apply _).pow_const 2)
          (pi_eval_integrable v (h2 v))
    have hmul : Integrable (fun ε : Fin n → ℝ => (ε p * ε q) * (ε r * ε s)) (Measure.pi μ) :=
      (hpair p q).integrable_mul (hpair r s)
    simpa only [← mul_assoc] using hmul
  have hpow_eq : (fun ε : Fin n → ℝ => (∑ i, a i * ε i) ^ 4) =
      fun ε => ∑ i, ∑ j, ∑ k, ∑ l, (a i * a j * a k * a l) * (ε i * ε j * ε k * ε l) := by
    ext ε
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hpi_zero : ∀ p q r s : Fin n, p ∉ ({q, r, s} : Finset (Fin n)) →
      ∫ ε : Fin n → ℝ, ε p * ε q * ε r * ε s ∂(Measure.pi μ) = 0 := by
    intro p q r s hp
    let H : (({q, r, s} : Finset (Fin n)) → ℝ) → ℝ := fun v =>
      v ⟨q, Finset.mem_insert_self _ _⟩ *
      (v ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ *
      v ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    have hH : Measurable H :=
      (measurable_pi_apply _).mul ((measurable_pi_apply _).mul (measurable_pi_apply _))
    have heq : (fun ε : Fin n → ℝ => ε p * ε q * ε r * ε s) =
        fun ε => ε p * H (fun t => ε t.1) := by
      ext ε; simp [H, mul_assoc]
    rw [heq]
    exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) hp measurable_id (h0 p) hH
  have hpair_prod : ∀ p q : Fin n, p ≠ q →
      ∫ ε : Fin n → ℝ, ε p ^ 2 * ε q ^ 2 ∂(Measure.pi μ) = sigmaSq ^ 2 := by
    intro p q hpq
    have heq : (fun ε : Fin n → ℝ => ε p ^ 2 * ε q ^ 2) =
        fun ε => (fun u : ℝ => u ^ 2) (ε p) * ((fun t : ({q} : Finset (Fin n)) => ε t)
          ⟨q, Finset.mem_singleton_self q⟩) ^ 2 := by
      ext ε; rfl
    rw [heq, pi_coord_mul_factor_eq_mul (f := fun u : ℝ => u ^ 2)
      (Finset.notMem_singleton.mpr hpq) (measurable_id.pow_const 2)
      ((measurable_pi_apply _).pow_const 2), hm2 p]
    have hq : ∫ ε : Fin n → ℝ, ((fun t : ({q} : Finset (Fin n)) => ε t)
        ⟨q, Finset.mem_singleton_self q⟩) ^ 2 ∂(Measure.pi μ) = sigmaSq := by
      simpa using (pi_eval_integral (f := fun u : ℝ => u ^ 2) q
        (measurable_id.pow_const 2)).trans (hm2 q)
    rw [hq, sq]
  have hterm_le : ∀ i j k l : Fin n,
      a i * a j * a k * a l * ∫ ε : Fin n → ℝ, ε i * ε j * ε k * ε l ∂(Measure.pi μ) ≤
        (if i = j then if j = k then if k = l then M4 * a i ^ 4 else 0 else 0 else 0) +
        (if i = j then if k = l then sigmaSq ^ 2 * a i ^ 2 * a k ^ 2 else 0 else 0) +
        (if i = k then if j = l then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) +
        (if i = l then if j = k then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) := by
    intro i j k l
    rcases four_tuple_decomposition i j k l with h1111 | h1122 | h1212 | h1221 | hzero
    · rcases h1111 with ⟨rfl, rfl, rfl⟩
      simp only [↓reduceIte]
      have hpow4 : (fun ε : Fin n → ℝ => ε i * ε i * ε i * ε i) =
          fun ε => (fun u : ℝ => u ^ 4) (ε i) := by ext ε; ring
      rw [hpow4, pi_eval_integral (f := fun u : ℝ => u ^ 4) i (measurable_id.pow_const 4)]
      have hle : a i * a i * a i * a i * ∫ u, u ^ 4 ∂(μ i) ≤ M4 * a i ^ 4 := by
        have ha4 : a i * a i * a i * a i = a i ^ 4 := by ring
        rw [ha4]
        exact (mul_le_mul_of_nonneg_left (hm4 i) (by positivity)).trans_eq (mul_comm _ _)
      have hsq_nn : 0 ≤ sigmaSq ^ 2 * a i ^ 2 * a i ^ 2 := by positivity
      linarith
    · rcases h1122 with ⟨rfl, rfl, hik⟩
      simp only [hik, ↓reduceIte]
      have hid : (fun ε : Fin n → ℝ => ε i * ε i * ε k * ε k) = fun ε => ε i ^ 2 * ε k ^ 2 := by
        ext ε; ring
      rw [hid, hpair_prod i k hik]
      have ha_eq : a i * a i * a k * a k * sigmaSq ^ 2 = sigmaSq ^ 2 * a i ^ 2 * a k ^ 2 := by
        ring
      have h1_nn : 0 ≤ (if k = i then M4 * a i ^ 4 else 0) := by split_ifs <;> positivity
      have h2_nn : 0 ≤ (if k = i then sigmaSq ^ 2 * a i ^ 2 * a i ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    · rcases h1212 with ⟨rfl, rfl, hij⟩
      simp only [hij, ↓reduceIte]
      have hid : (fun ε : Fin n → ℝ => ε i * ε j * ε i * ε j) = fun ε => ε i ^ 2 * ε j ^ 2 := by
        ext ε; ring
      rw [hid, hpair_prod i j hij]
      have ha_eq : a i * a j * a i * a j * sigmaSq ^ 2 = sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 := by
        ring
      have h1_nn : 0 ≤ (if j = i then sigmaSq ^ 2 * a i ^ 2 * a i ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    · rcases h1221 with ⟨rfl, rfl, hij⟩
      simp only [hij, ↓reduceIte]
      have hid : (fun ε : Fin n → ℝ => ε i * ε j * ε j * ε i) = fun ε => ε i ^ 2 * ε j ^ 2 := by
        ext ε; ring
      rw [hid, hpair_prod i j hij]
      have ha_eq : a i * a j * a j * a i * sigmaSq ^ 2 = sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 := by
        ring
      have h1_nn : 0 ≤ (if j = i then sigmaSq ^ 2 * a i ^ 2 * a i ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    · have hz : ∫ ε : Fin n → ℝ, ε i * ε j * ε k * ε l ∂(Measure.pi μ) = 0 := by
        rcases hzero with hi | hj | hk | hl
        · exact hpi_zero i j k l hi
        · have hs : (fun ε : Fin n → ℝ => ε i * ε j * ε k * ε l) =
              fun ε => ε j * ε i * ε k * ε l := by ext ε; ring
          rw [hs]; exact hpi_zero j i k l hj
        · have hs : (fun ε : Fin n → ℝ => ε i * ε j * ε k * ε l) =
              fun ε => ε k * ε i * ε j * ε l := by ext ε; ring
          rw [hs]; exact hpi_zero k i j l hk
        · have hs : (fun ε : Fin n → ℝ => ε i * ε j * ε k * ε l) =
              fun ε => ε l * ε i * ε j * ε k := by ext ε; ring
          rw [hs]; exact hpi_zero l i j k hl
      rw [hz, mul_zero]
      have hn1 : 0 ≤ if i = j then if j = k then if k = l then M4 * a i ^ 4 else 0
          else 0 else 0 := by
        split_ifs <;> positivity
      have hn2 : 0 ≤ if i = j then if k = l then sigmaSq ^ 2 * a i ^ 2 * a k ^ 2 else 0 else 0 := by
        split_ifs <;> positivity
      have hn3 : 0 ≤ if i = k then if j = l then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0 := by
        split_ifs <;> positivity
      have hn4 : 0 ≤ if i = l then if j = k then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0 := by
        split_ifs <;> positivity
      linarith
  have hsum_int : ∫ ε : Fin n → ℝ, (∑ i, a i * ε i) ^ 4 ∂(Measure.pi μ) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (a i * a j * a k * a l) * ∫ ε : Fin n → ℝ, ε i * ε j * ε k * ε l ∂(Measure.pi μ) := by
    rw [hpow_eq, integral_finsetSum _ fun i _ => integrable_finset_sum' _ fun j _ =>
      integrable_finset_sum' _ fun k _ => integrable_finset_sum' _ fun l _ =>
        (hint_term i j k l).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finset_sum' _ fun k _ =>
      integrable_finset_sum' _ fun l _ => (hint_term i j k l).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finset_sum' _ fun l _ =>
      (hint_term i j k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hint_term i j k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rw [hsum_int]
  have hmaj := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm_le i j k l
  have ha4_bound : ∑ i, a i ^ 4 ≤ (∑ i, a i ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hdiag : (∑ i, a i ^ 4) = ∑ i, a i ^ 2 * a i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag]
    exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (fun j _ => mul_nonneg (sq_nonneg (a i)) (sq_nonneg (a j))) (Finset.mem_univ i)
  have hprod_sq : ∀ (x y : Fin n → ℝ),
      (∑ i, ∑ j, sigmaSq ^ 2 * x i ^ 2 * y j ^ 2) =
        sigmaSq ^ 2 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) := by
    intro x y
    calc
      (∑ i, ∑ j, sigmaSq ^ 2 * x i ^ 2 * y j ^ 2)
          = ∑ i, (sigmaSq ^ 2 * x i ^ 2) * ∑ j, y j ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = (∑ i, sigmaSq ^ 2 * x i ^ 2) * ∑ j, y j ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = sigmaSq ^ 2 * (∑ i, x i ^ 2) * ∑ j, y j ^ 2 := by
            congr 1; exact (Finset.mul_sum _ _ _).symm
  have h11 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i = j then if j = k then if k = l then M4 * a i ^ 4 else 0 else 0 else 0) =
      M4 * ∑ i, a i ^ 4 := by
    simp [Finset.mul_sum]
  have h12 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i = j then if k = l then sigmaSq ^ 2 * a i ^ 2 * a k ^ 2 else 0 else 0) =
      sigmaSq ^ 2 * (∑ i, a i ^ 2) ^ 2 := by
    have hin : ∀ i : Fin n,
        (∑ j, ∑ k, ∑ l, if i = j then if k = l then sigmaSq ^ 2 * a i ^ 2 * a k ^ 2
          else 0 else 0) = ∑ k, sigmaSq ^ 2 * a i ^ 2 * a k ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hij => by simp [hij.symm]) (by simp)]
      simp
    simp_rw [hin]
    rw [hprod_sq a a, mul_assoc, ← sq]
  have h13 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i = k then if j = l then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) =
      sigmaSq ^ 2 * (∑ i, a i ^ 2) ^ 2 := by
    have hin : ∀ i j : Fin n,
        (∑ k, ∑ l, if i = k then if j = l then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) =
          sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 := fun i j => by
      rw [Finset.sum_eq_single i (fun k _ hik => by simp [hik.symm]) (by simp)]
      simp
    simp_rw [hin]
    rw [hprod_sq a a, mul_assoc, ← sq]
  have h14 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i = l then if j = k then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) =
      sigmaSq ^ 2 * (∑ i, a i ^ 2) ^ 2 := by
    have hin : ∀ i j : Fin n,
        (∑ k, ∑ l, if i = l then if j = k then sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 else 0 else 0) =
          sigmaSq ^ 2 * a i ^ 2 * a j ^ 2 := fun i j => by
      rw [Finset.sum_eq_single j (fun k _ hjk => by simp [hjk.symm]) (by simp)]
      simp
    simp_rw [hin]
    rw [hprod_sq a a, mul_assoc, ← sq]
  simp only [Finset.sum_add_distrib] at hmaj
  nlinarith [mul_le_mul_of_nonneg_left ha4_bound hM4_nn]

/-! ### 4. Conditional MSE of symmetric quadratic estimators and Gaussian MSE identity -/

private lemma quadForm_affine_expand {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (fVec ε : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) =
      (∑ i, ∑ j, A i j * fVec i * fVec j) +
      2 * (∑ i, (∑ j, A i j * fVec j) * ε i) +
      (∑ i, ∑ j, A i j * ε i * ε j) := by
  have hcross : (∑ i, ∑ j, A i j * fVec i * ε j) = ∑ i, (∑ j, A i j * fVec j) * ε i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.apply i j]
  have hexp : (∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) =
      (∑ i, ∑ j, A i j * fVec i * fVec j) +
      (∑ i, ∑ j, A i j * fVec i * ε j) +
      (∑ i, ∑ j, A i j * ε i * fVec j) +
      (∑ i, ∑ j, A i j * ε i * ε j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcross2 : (∑ i, ∑ j, A i j * ε i * fVec j) = ∑ i, (∑ j, A i j * fVec j) * ε i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma integrable_pi_affine_quadForm {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (fVec : Fin n → ℝ) :
    Integrable (fun ε : Fin n → ℝ => ∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j))
      (Measure.pi μ) := by
  have heq : (fun ε : Fin n → ℝ => ∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) =
      fun ε => ((∑ i, ∑ j, A i j * fVec i * fVec j) +
        2 * ∑ i, (∑ j, A i j * fVec j) * ε i) +
        ∑ i, ∑ j, A i j * ε i * ε j := by
    ext ε; exact quadForm_affine_expand hA fVec ε
  rw [heq]
  have h1 : ∀ i, Integrable (fun u : ℝ => u) (μ i) := fun i => integrable_id_of_sq (h2 i)
  exact ((integrable_const _).add ((integrable_pi_linear h1 _).const_mul 2)).add
    (integrable_pi_quadForm h2 A)

private lemma memLp_pi_linear {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i)) (b : Fin n → ℝ) :
    MemLp (fun ε : Fin n → ℝ => 2 * ∑ i, b i * ε i) 2 (Measure.pi μ) := by
  have hmeas : Measurable (fun ε : Fin n → ℝ => 2 * ∑ i, b i * ε i) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hsum : (fun ε : Fin n → ℝ => (2 * ∑ i, b i * ε i) ^ 2) =
      fun ε => ∑ i, ∑ j, (4 * b i * b j) * (ε i * ε j) := by
    ext ε
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ =>
    (integrable_pi_prod_pair h2 i j).const_mul _

private lemma memLp_pi_quadForm_centered {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (sigmaSq : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hTr : A.trace = 1) :
    MemLp (fun ε : Fin n → ℝ => (∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq) 2 (Measure.pi μ) := by
  have hmW : Measurable (fun ε : Fin n → ℝ => (∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq) :=
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)).sub_const _
  rw [memLp_two_iff_integrable_sq hmW.aestronglyMeasurable]
  have hpow : (fun ε : Fin n → ℝ => ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq) ^ 2) =
      fun ε => ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (A p.1 p.2 * A q.1 q.2) *
          (centeredPairTerm sigmaSq p.1 p.2 ε * centeredPairTerm sigmaSq q.1 q.2 ε) := by
    ext ε
    have hsub := quadForm_sub_trace_eq_sum_centeredPairTerm sigmaSq A ε
    rw [hTr, mul_one] at hsub
    rw [hsub, sq, ← Fintype.sum_prod_type' (fun i j => A i j * centeredPairTerm sigmaSq i j ε),
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hpow]
  exact integrable_finset_sum' _ fun p _ => integrable_finset_sum' _ fun q _ =>
    (integrable_centeredPairTerm_mul h4 sigmaSq p.1 p.2 q.1 q.2).const_mul _

/-- Conditional MSE bound for a symmetric trace-one quadratic estimator `(f + ε)ᵀ A (f + ε)`:
`E[((f + ε)ᵀ A (f + ε) - σ²)²] ≤ (fᵀ A f)² + 8 σ² ‖A f‖₂² + 4 M₄ tr(A²)`
(`m.tex:1525--1542, 2474--2492`). -/
theorem integral_pi_affine_quadForm_mse_le {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq M4 : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = sigmaSq) (h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i))
    (hsq4 : ∀ i, ∫ u, (u ^ 2 - sigmaSq) ^ 2 ∂(μ i) ≤ M4) (hM4_nn : 0 ≤ M4)
    (hsig4 : sigmaSq ^ 2 ≤ M4) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hTr : A.trace = 1) (fVec : Fin n → ℝ) :
    ∫ ε : Fin n → ℝ,
        ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - sigmaSq) ^ 2 ∂(Measure.pi μ) ≤
      (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 +
        8 * sigmaSq * ∑ i, (∑ j, A i j * fVec j) ^ 2 + 4 * M4 * (A * A).trace := by
  have h2 : ∀ r, Integrable (fun u : ℝ => u ^ 2) (μ r) := fun r =>
    integrable_pow_of_four (h4 r) (by omega)
  have h1 : ∀ r, Integrable (fun u : ℝ => u) (μ r) := fun r => integrable_id_of_sq (h2 r)
  set B : ℝ := ∑ i, ∑ j, A i j * fVec i * fVec j
  set b : Fin n → ℝ := fun i => ∑ j, A i j * fVec j
  let L : (Fin n → ℝ) → ℝ := fun ε => 2 * ∑ i, b i * ε i
  let W : (Fin n → ℝ) → ℝ := fun ε => (∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq
  have hL_lp : MemLp L 2 (Measure.pi μ) := memLp_pi_linear h2 b
  have hW_lp : MemLp W 2 (Measure.pi μ) := memLp_pi_quadForm_centered h4 sigmaSq A hTr
  have hLW_lp : MemLp (fun ε => L ε + W ε) 2 (Measure.pi μ) := hL_lp.add hW_lp
  have hL_int0 : ∫ ε, L ε ∂(Measure.pi μ) = 0 := by
    simp only [L, integral_const_mul, integral_pi_linear_eq_zero h1 h0, mul_zero]
  have hW_int0 : ∫ ε, W ε ∂(Measure.pi μ) = 0 := by
    simp only [W]
    rw [integral_sub (integrable_pi_quadForm h2 A) (integrable_const _),
      integral_pi_quadForm_eq_trace h0 h2 hm2 A, hTr, mul_one,
      integral_const, probReal_univ, one_smul, sub_self]
  have hdec : (fun ε : Fin n → ℝ =>
      ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - sigmaSq) ^ 2) =
      fun ε => B ^ 2 + 2 * B * (L ε + W ε) + (L ε + W ε) ^ 2 := by
    ext ε
    have hquad := quadForm_affine_expand hA fVec ε
    have hq' : (∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - sigmaSq =
        B + (L ε + W ε) := by
      simp only [B, b, L, W]; linarith
    rw [hq']; ring
  have hcross_int : Integrable (fun ε => 2 * B * (L ε + W ε)) (Measure.pi μ) :=
    ((hL_lp.integrable one_le_two).add (hW_lp.integrable one_le_two)).const_mul _
  have hsplit_int : Integrable (fun ε => B ^ 2 + 2 * B * (L ε + W ε)) (Measure.pi μ) :=
    (integrable_const _).add hcross_int
  have hLW_int_sq : Integrable (fun ε => (L ε + W ε) ^ 2) (Measure.pi μ) := hLW_lp.integrable_sq
  rw [hdec, integral_add hsplit_int hLW_int_sq,
    integral_add (integrable_const _) hcross_int,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_add (hL_lp.integrable one_le_two) (hW_lp.integrable one_le_two), hL_int0, hW_int0,
    add_zero, mul_zero, add_zero]
  have hLW_le : ∫ ε, (L ε + W ε) ^ 2 ∂(Measure.pi μ) ≤
      2 * ∫ ε, L ε ^ 2 ∂(Measure.pi μ) + 2 * ∫ ε, W ε ^ 2 ∂(Measure.pi μ) := by
    have hpt : ∀ ε : Fin n → ℝ, (L ε + W ε) ^ 2 ≤ 2 * L ε ^ 2 + 2 * W ε ^ 2 := fun ε => by
      nlinarith [sq_nonneg (L ε - W ε)]
    have hrhs : Integrable (fun ε => 2 * L ε ^ 2 + 2 * W ε ^ 2) (Measure.pi μ) :=
      (hL_lp.integrable_sq.const_mul 2).add (hW_lp.integrable_sq.const_mul 2)
    have hint_le := integral_mono hLW_lp.integrable_sq hrhs hpt
    rw [integral_add (hL_lp.integrable_sq.const_mul 2) (hW_lp.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hint_le
    exact hint_le
  have hL_sq : ∫ ε, L ε ^ 2 ∂(Measure.pi μ) = 4 * sigmaSq * ∑ i, b i ^ 2 := by
    have hid : (fun ε : Fin n → ℝ => L ε ^ 2) = fun ε => 4 * (∑ i, b i * ε i) ^ 2 := by
      ext ε; simp only [L]; ring
    rw [hid, integral_const_mul, integral_pi_linear_sq_eq h0 h2 hm2 b]
    ring
  have hW_sq : ∫ ε, W ε ^ 2 ∂(Measure.pi μ) ≤ 2 * M4 * (A * A).trace := by
    simpa only [W, hTr, mul_one] using
      integral_pi_quadForm_centered_sq_le h0 hm2 h4 hsq4 hM4_nn hsig4 hA
  nlinarith

private lemma integral_pi_linear_mul_quadForm_centered_eq_zero {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {sigmaSq : ℝ} (h0 : ∀ i, ∫ u, u ∂(μ i) = 0)
    (h3 : ∀ i, Integrable (fun u : ℝ => u ^ 3) (μ i))
    (hm3 : ∀ i, ∫ u, u ^ 3 ∂(μ i) = 0) (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ε : Fin n → ℝ, (∑ p, b p * ε p) * ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace)
      ∂(Measure.pi μ) = 0 := by
  have h2 : ∀ r, Integrable (fun u : ℝ => u ^ 2) (μ r) := fun r => by
    have habs : Integrable (fun u : ℝ => |u| ^ 3) (μ r) := by
      simpa [← Real.norm_eq_abs, norm_pow] using (h3 r).norm
    have hdom : Integrable (fun u : ℝ => |u| ^ 3 + 1) (μ r) := habs.add (integrable_const 1)
    refine hdom.mono' (continuous_pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs u]
    rcases le_or_gt |u| 1 with hu | hu
    · have h1 : |u| ^ 2 ≤ (1 : ℝ) := pow_le_one₀ (abs_nonneg u) hu
      have h30 : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      change |u| ^ 2 ≤ |u| ^ 3 + 1
      linarith
    · have h23 : |u| ^ 2 ≤ |u| ^ 3 := pow_le_pow_right₀ hu.le (by omega : 2 ≤ 3)
      change |u| ^ 2 ≤ |u| ^ 3 + 1
      linarith
  have h1 : ∀ r, Integrable (fun u : ℝ => u) (μ r) := fun r => integrable_id_of_sq (h2 r)
  have hint : ∀ p i j : Fin n,
      Integrable (fun ε : Fin n → ℝ => ε p * centeredPairTerm sigmaSq i j ε) (Measure.pi μ) := by
    intro p i j
    by_cases hij : i = j
    · subst hij
      simp only [centeredPairTerm, ↓reduceIte]
      by_cases hpi : p = i
      · subst hpi
        have hsub : (fun ε : Fin n → ℝ => ε p * (ε p ^ 2 - sigmaSq)) =
            fun ε => ε p ^ 3 - sigmaSq * ε p := by ext ε; ring
        rw [hsub]
        exact (pi_eval_integrable p (h3 p)).sub ((pi_eval_integrable p (h1 p)).const_mul sigmaSq)
      · have hH : Integrable (fun ε : Fin n → ℝ =>
            ((fun t : ({i} : Finset (Fin n)) => ε t) ⟨i, Finset.mem_singleton_self i⟩) ^ 2 -
              sigmaSq) (Measure.pi μ) :=
          (pi_eval_integrable i (h2 i)).sub (integrable_const sigmaSq)
        exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr hpi) measurable_id (h1 p)
          (((measurable_pi_apply _).pow_const 2).sub_const sigmaSq) hH
    · simp only [centeredPairTerm, hij, ↓reduceIte]
      by_cases hpi : p = i
      · subst hpi
        have hsub : (fun ε : Fin n → ℝ => ε p * (ε p * ε j)) =
            fun ε => ε p ^ 2 * ((fun t : ({j} : Finset (Fin n)) => ε t)
              ⟨j, Finset.mem_singleton_self j⟩) := by
          ext ε; ring
        rw [hsub]
        exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr hij)
          (measurable_id.pow_const 2) (h2 p) (measurable_pi_apply _) (pi_eval_integrable j (h1 j))
      · by_cases hpj : p = j
        · subst hpj
          have hsub : (fun ε : Fin n → ℝ => ε p * (ε i * ε p)) =
              fun ε => ε p ^ 2 * ((fun t : ({i} : Finset (Fin n)) => ε t)
                ⟨i, Finset.mem_singleton_self i⟩) := by
            ext ε; ring
          rw [hsub]
          exact pi_coord_mul_factor_integrable (Finset.notMem_singleton.mpr (Ne.symm hij))
            (measurable_id.pow_const 2) (h2 p) (measurable_pi_apply _) (pi_eval_integrable i (h1 i))
        · have hp_not : p ∉ ({i, j} : Finset (Fin n)) := by simp [hpi, hpj]
          have hH : Integrable (fun ε : Fin n → ℝ =>
              ((fun t : ({i, j} : Finset (Fin n)) => ε t) ⟨i, Finset.mem_insert_self _ _⟩) *
              ((fun t : ({i, j} : Finset (Fin n)) => ε t)
                ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)) (Measure.pi μ) :=
            integrable_pi_prod_pair h2 i j
          exact pi_coord_mul_factor_integrable hp_not measurable_id (h1 p)
            ((measurable_pi_apply _).mul (measurable_pi_apply _)) hH
  have hexp : (fun ε : Fin n → ℝ =>
      (∑ p, b p * ε p) * ((∑ i, ∑ j, A i j * ε i * ε j) - sigmaSq * A.trace)) =
      fun ε => ∑ p, ∑ i, ∑ j, (b p * A i j) * (ε p * centeredPairTerm sigmaSq i j ε) := by
    ext ε
    rw [quadForm_sub_trace_eq_sum_centeredPairTerm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum _ fun p _ => integrable_finset_sum' _ fun i _ =>
    integrable_finset_sum' _ fun j _ => (hint p i j).const_mul _]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finset_sum' _ fun j _ => (hint p i j).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint p i j).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul]
  have hz : ∫ ε : Fin n → ℝ, ε p * centeredPairTerm sigmaSq i j ε ∂(Measure.pi μ) = 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [centeredPairTerm, ↓reduceIte]
      by_cases hpi : p = i
      · subst hpi
        have hsub : (fun ε : Fin n → ℝ => ε p * (ε p ^ 2 - sigmaSq)) =
            fun ε => ε p ^ 3 - sigmaSq * ε p := by ext ε; ring
        rw [hsub, integral_sub (pi_eval_integrable p (h3 p))
          ((pi_eval_integrable p (h1 p)).const_mul sigmaSq),
          pi_eval_integral (f := fun u : ℝ => u ^ 3) p (measurable_id.pow_const 3),
          integral_const_mul,
          pi_eval_integral (f := fun u : ℝ => u) p measurable_id,
          hm3 p, h0 p, mul_zero, sub_zero]
      · exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u)
          (Finset.notMem_singleton.mpr hpi) measurable_id (h0 p)
          (((measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩).pow_const 2).sub_const sigmaSq)
    · simp only [centeredPairTerm, hij, ↓reduceIte]
      by_cases hpi : p = i
      · subst hpi
        have hsub : (fun ε : Fin n → ℝ => ε p * (ε p * ε j)) =
            fun ε => ε j * ((fun t : ({p} : Finset (Fin n)) => ε t)
              ⟨p, Finset.mem_singleton_self p⟩) ^ 2 := by
          ext ε; ring
        rw [hsub]
        exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u)
          (Finset.notMem_singleton.mpr (Ne.symm hij)) measurable_id (h0 j)
          ((measurable_pi_apply _).pow_const 2)
      · by_cases hpj : p = j
        · subst hpj
          have hsub : (fun ε : Fin n → ℝ => ε p * (ε i * ε p)) =
              fun ε => ε i * ((fun t : ({p} : Finset (Fin n)) => ε t)
                ⟨p, Finset.mem_singleton_self p⟩) ^ 2 := by
            ext ε; ring
          rw [hsub]
          exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u)
            (Finset.notMem_singleton.mpr hij) measurable_id (h0 i)
            ((measurable_pi_apply _).pow_const 2)
        · have hp_not : p ∉ ({i, j} : Finset (Fin n)) := by simp [hpi, hpj]
          have hsub : (fun ε : Fin n → ℝ => ε p * (ε i * ε j)) =
              fun ε => ε p *
                ((fun t : ({i, j} : Finset (Fin n)) => ε t) ⟨i, Finset.mem_insert_self _ _⟩ *
                (fun t : ({i, j} : Finset (Fin n)) => ε t)
                  ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) := by
            ext ε; rfl
          rw [hsub]
          exact pi_coord_mul_factor_eq_zero (f := fun u : ℝ => u) hp_not measurable_id (h0 p)
            ((measurable_pi_apply _).mul (measurable_pi_apply _))
  rw [hz, mul_zero]

/-- Exact Gaussian conditional MSE formula (`eq:quadratic-risk-simulation`, `m.tex:818--824`):
for any symmetric trace-one matrix `A`, mean vector `fVec`, and i.i.d. `N(0, σ²)` errors,
`E[(Yᵀ A Y - σ²)²] = (fᵀ A f)² + 2 σ⁴ tr(A²) + 4 σ² fᵀ A² f`. -/
theorem condMSE_quadraticForm_gaussian_eq {n : ℕ} (v : ℝ≥0) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hTr : A.trace = 1) (fVec : Fin n → ℝ) :
    ∫ ε : Fin n → ℝ,
        ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - (v : ℝ)) ^ 2
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v) =
      (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 +
        2 * (v : ℝ) ^ 2 * (A * A).trace +
        4 * (v : ℝ) * ∑ i, ∑ j, (A * A) i j * fVec i * fVec j := by
  let μ : Fin n → Measure ℝ := fun _ => gaussianReal 0 v
  have h0 : ∀ i, ∫ u, u ∂(μ i) = 0 := fun _ => integral_id_gaussianReal
  have hm2 : ∀ i, ∫ u, u ^ 2 ∂(μ i) = (v : ℝ) := fun _ => by
    rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  have h4 : ∀ i, Integrable (fun u : ℝ => u ^ 4) (μ i) := fun _ =>
    TauCeti.integrable_pow_gaussianReal 0 v 4
  have h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (μ i) := fun i =>
    integrable_pow_of_four (h4 i) (by omega)
  have h3 : ∀ i, Integrable (fun u : ℝ => u ^ 3) (μ i) := fun i =>
    integrable_pow_of_four (h4 i) (by omega)
  have hm3 : ∀ i, ∫ u, u ^ 3 ∂(μ i) = 0 := fun _ => by
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
    simpa [centralMoment, Pi.sub_apply] using hcm
  have hsq4 : ∀ i, ∫ u, (u ^ 2 - (v : ℝ)) ^ 2 ∂(μ i) = 2 * (v : ℝ) ^ 2 := fun i => by
    have hm4_eq : ∫ u, u ^ 4 ∂(μ i) = 3 * (v : ℝ) ^ 2 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    have hid : (fun u : ℝ => (u ^ 2 - (v : ℝ)) ^ 2) =
        fun u => (u ^ 4 - 2 * (v : ℝ) * u ^ 2) + (v : ℝ) ^ 2 := by ext u; ring
    have hsub : Integrable (fun u : ℝ => u ^ 4 - 2 * (v : ℝ) * u ^ 2) (μ i) :=
      (h4 i).sub ((h2 i).const_mul _)
    rw [hid, integral_add hsub (integrable_const _), integral_sub (h4 i) ((h2 i).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm4_eq, hm2 i]
    ring
  set B : ℝ := ∑ i, ∑ j, A i j * fVec i * fVec j
  set b : Fin n → ℝ := fun i => ∑ j, A i j * fVec j
  let L : (Fin n → ℝ) → ℝ := fun ε => 2 * ∑ i, b i * ε i
  let W : (Fin n → ℝ) → ℝ := fun ε => (∑ i, ∑ j, A i j * ε i * ε j) - (v : ℝ)
  have h1 : ∀ i, Integrable (fun u : ℝ => u) (μ i) := fun i => integrable_id_of_sq (h2 i)
  have hL_lp : MemLp L 2 (Measure.pi μ) := memLp_pi_linear h2 b
  have hW_lp : MemLp W 2 (Measure.pi μ) := memLp_pi_quadForm_centered h4 (v : ℝ) A hTr
  have hL_int0 : ∫ ε, L ε ∂(Measure.pi μ) = 0 := by
    simp only [L, integral_const_mul, integral_pi_linear_eq_zero h1 h0, mul_zero]
  have hW_int0 : ∫ ε, W ε ∂(Measure.pi μ) = 0 := by
    simp only [W]
    rw [integral_sub (integrable_pi_quadForm h2 A) (integrable_const _),
      integral_pi_quadForm_eq_trace h0 h2 hm2 A, hTr, mul_one,
      integral_const, probReal_univ, one_smul, sub_self]
  have hdec : (fun ε : Fin n → ℝ =>
      ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - (v : ℝ)) ^ 2) =
      fun ε => (B ^ 2 + 2 * B * (L ε + W ε)) +
        ((L ε ^ 2 + W ε ^ 2) + 2 * (L ε * W ε)) := by
    ext ε
    have hquad := quadForm_affine_expand hA fVec ε
    have hq' : (∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - (v : ℝ) =
        B + (L ε + W ε) := by
      simp only [B, b, L, W]; linarith
    rw [hq']; ring
  have hcross1 : Integrable (fun ε => 2 * B * (L ε + W ε)) (Measure.pi μ) :=
    ((hL_lp.integrable one_le_two).add (hW_lp.integrable one_le_two)).const_mul _
  have hLW_mul : Integrable (fun ε => L ε * W ε) (Measure.pi μ) := hL_lp.integrable_mul hW_lp
  have hL_sq : ∫ ε, L ε ^ 2 ∂(Measure.pi μ) = 4 * (v : ℝ) * ∑ i, b i ^ 2 := by
    have hid : (fun ε : Fin n → ℝ => L ε ^ 2) = fun ε => 4 * (∑ i, b i * ε i) ^ 2 := by
      ext ε; simp only [L]; ring
    rw [hid, integral_const_mul, integral_pi_linear_sq_eq h0 h2 hm2 b]
    ring
  have hW_sq : ∫ ε, W ε ^ 2 ∂(Measure.pi μ) = 2 * (v : ℝ) ^ 2 * (A * A).trace := by
    have heq := integral_pi_quadForm_centered_sq h0 hm2 h4 hA
    simp only [hTr, mul_one, W] at heq ⊢
    rw [heq]
    have hsplit : (∑ i, ∑ j, A i j ^ 2) =
        (∑ i, A i i ^ 2) + ∑ i, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [← sum_sq_eq_trace_mul_self hA, hsplit]
    have hs1 : ∑ i, A i i ^ 2 * ∫ u, (u ^ 2 - (v : ℝ)) ^ 2 ∂(μ i) =
        2 * (v : ℝ) ^ 2 * ∑ i, A i i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsq4 i]; ring
    rw [hs1]
    ring
  have hcross_zero : ∫ ε, L ε * W ε ∂(Measure.pi μ) = 0 := by
    have hid : (fun ε : Fin n → ℝ => L ε * W ε) =
        fun ε => 2 * ((∑ p, b p * ε p) * ((∑ i, ∑ j, A i j * ε i * ε j) - (v : ℝ) * A.trace)) := by
      ext ε; simp only [L, W, hTr, mul_one]; ring
    rw [hid, integral_const_mul, integral_pi_linear_mul_quadForm_centered_eq_zero h0 h3 hm3 b A,
      mul_zero]
  have hb_eq : (∑ i, b i ^ 2) = ∑ r, ∑ s, (A * A) r s * fVec r * fVec s := by
    calc
      ∑ i, b i ^ 2 = ∑ i, (∑ r, A i r * fVec r) * (∑ s, A i s * fVec s) := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [sq]
      _ = ∑ r, ∑ s, (∑ i, A r i * A i s) * fVec r * fVec s := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hA.apply i r]
          ring
      _ = ∑ r, ∑ s, (A * A) r s * fVec r * fVec s := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
  have hint_const_cross : Integrable (fun ε : Fin n → ℝ => B ^ 2 + 2 * B * (L ε + W ε))
      (Measure.pi μ) := (integrable_const _).add hcross1
  have hint_L2 : Integrable (fun ε : Fin n → ℝ => L ε ^ 2) (Measure.pi μ) := hL_lp.integrable_sq
  have hint_W2 : Integrable (fun ε : Fin n → ℝ => W ε ^ 2) (Measure.pi μ) := hW_lp.integrable_sq
  have hint_L2W2 : Integrable (fun ε : Fin n → ℝ => L ε ^ 2 + W ε ^ 2) (Measure.pi μ) :=
    hint_L2.add hint_W2
  have hint_quad_terms : Integrable (fun ε : Fin n → ℝ => (L ε ^ 2 + W ε ^ 2) + 2 * (L ε * W ε))
      (Measure.pi μ) := hint_L2W2.add (hLW_mul.const_mul 2)
  change (∫ ε : Fin n → ℝ,
      ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - (v : ℝ)) ^ 2 ∂(Measure.pi μ)) = _
  rw [hdec, integral_add hint_const_cross hint_quad_terms,
    integral_add (integrable_const _) hcross1,
    integral_add hint_L2W2 (hLW_mul.const_mul 2),
    integral_add hint_L2 hint_W2,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_add (hL_lp.integrable one_le_two) (hW_lp.integrable one_le_two), hL_int0, hW_int0,
    integral_const_mul, hcross_zero, hL_sq, hW_sq, hb_eq]
  ring

end Papers.arxiv_2609_08783
