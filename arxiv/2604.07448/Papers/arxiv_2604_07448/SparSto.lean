module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Paganelli, Michele Grossi, Andrea
   Giachero, Thomas E. O'Brien, Oriel Kiss, "When is randomization advantageous in quantum
   simulation?", arXiv:2604.07448, https://arxiv.org/abs/2604.07448. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_07448.LCU
public import Papers.arxiv_2604_07448.QSVT
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# SparSto Stochastic Hamiltonian Estimator and Coefficient Variance Proxy

This module formalizes the SparSto stochastic Hamiltonian estimator, expected term count,
coefficient variance proxy `Var_coeff[Ĥ] := ‖u⃗‖₁`, and moment/variance identities from
Paganelli, Grossi, Giachero, O'Brien, and Kiss,
*When is randomization advantageous in quantum simulation?* (`arXiv:2604.07448`),
Section 2.2.2 (`eq:u`), Section 3.2 (`theo:MainEstimatorVariance`, `eq:be_stochastic_scaling`,
`eq:sparse_qsvt_total_error`), and Appendix A (`theo:EstimatorVariance`).

## Main definitions

* `Papers.arxiv_2604_07448.sparstoEstimator`: stochastic Hamiltonian estimator
  `Ĥ(ω) = ∑ j, (c j / p j) * ξ j ω • H j`.
* `Papers.arxiv_2604_07448.expectedTermCount`: expected number of sampled terms
  `μ = ∑ j, p j`.
* `Papers.arxiv_2604_07448.sparstoUVector`: vector `u_j = (1 / p_j - 1) c_j^2` (`eq:u`).
* `Papers.arxiv_2604_07448.coeffVarianceProxy`: scalar variance proxy
  `Var_coeff[Ĥ] := ‖u⃗‖₁` (`eq:variance_result`).

## Main results

* `Papers.arxiv_2604_07448.coeffVarianceProxy_eq_zero_iff`,
  `Papers.arxiv_2604_07448.coeffVarianceProxy_ge_cauchy_schwarz`,
  `Papers.arxiv_2604_07448.coeffVarianceProxy_partition`: minimality at deterministic
  Trotterization (`p_j = 1`), Cauchy–Schwarz optimality, and the deterministic/sampled partition
  formulas from Section 2.2.2.
* `Papers.arxiv_2604_07448.sparsto_expectation_eq`: unbiasedness `𝔼[Ĥ] = H`.
* `Papers.arxiv_2604_07448.sparsto_second_moment_eq`: exact second moment
  `𝔼[Ĥ^2] = ∑_i (c_i^2 / p_i) H_i^2 + ∑_{i ≠ j} c_i c_j H_i H_j` (Appendix A).
* `Papers.arxiv_2604_07448.sparsto_operator_variance_eq`: exact operator variance
  `𝔼[(Ĥ - H)^2] = 𝔼[Ĥ^2] - H^2 = ∑_i (1 / p_i - 1) c_i^2 H_i^2`.
* `Papers.arxiv_2604_07448.sparsto_operator_variance_eq_smul_one_of_sq_eq_one` and
  `Papers.arxiv_2604_07448.norm_sparsto_operator_variance_le`: exact scalar-multiple identity
  `𝔼[Ĥ^2] - H^2 = Var_coeff[Ĥ] • 1` for involutory/Pauli terms (`H_i^2 = 1`) and general
  operator-norm bound `‖𝔼[Ĥ^2] - H^2‖ ≤ Var_coeff[Ĥ]` for `‖H_i‖ ≤ 1`.
* `Papers.arxiv_2604_07448.sparsto_scalar_coeff_variance_eq`: exact scalar variance identity
  `Var[∑_j (c_j / p_j) ξ_j] = Var_coeff[Ĥ]`.
* `Papers.arxiv_2604_07448.sparsto_state_l2_error_le`,
  `Papers.arxiv_2604_07448.sparsto_state_l1_error_le`, and
  `Papers.arxiv_2604_07448.sparse_qsvt_total_error_bound`: `√(Var_coeff[Ĥ])` error scaling and
  Sparse QSVT total error bound (`eq:sparse_qsvt_total_error`).
* `Papers.arxiv_2604_07448.sparsto_operator_variance_ne_coeffVarianceProxy_smul_one`: witness
  showing the `H_i^2` factor dropped in Appendix A (`main.tex:845–847`) is needed for equality
  unless `H_i^2 = 1`.
-/

public section

namespace Papers.arxiv_2604_07448

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval Matrix.Norms.L2Operator

/-! ### SparSto Estimator and Coefficient Variance Proxy Definitions -/

section SparStoDefs

/-- The `j`-th entry `u_j = (1 / p_j - 1) c_j^2` of the SparSto variance vector `u⃗`
(Section 2.2.2 `eq:u` and Appendix A `theo:EstimatorVariance`). -/
noncomputable def sparstoUVector {ι : Type*} (c : ι → ℝ) (p : ι → I) (j : ι) : ℝ :=
  (1 / (p j : ℝ) - 1) * (c j) ^ 2

lemma sparstoUVector_nonneg {ι : Type*} {c : ι → ℝ} {p : ι → I} {j : ι} (hp : 0 < (p j : ℝ)) :
    0 ≤ sparstoUVector c p j := by
  have hp1 : (p j : ℝ) ≤ 1 := (p j).2.2
  have hinv : 1 ≤ 1 / (p j : ℝ) := by
    rw [le_div_iff₀ hp]
    linarith
  exact mul_nonneg (sub_nonneg.mpr hinv) (sq_nonneg (c j))

variable {ι : Type*} [Fintype ι]

/-- The SparSto random Hamiltonian estimator
`Ĥ(ω) = ∑ j, ((c j / p j) * ξ j ω) • H j` (Section 2.2.2 and Theorem 3). -/
noncomputable def sparstoEstimator {Ω A : Type*} [AddCommMonoid A] [Module ℝ A]
    (c : ι → ℝ) (p : ι → I) (H : ι → A) (ξ : ι → Ω → ℝ) (ω : Ω) : A :=
  ∑ j, ((c j / (p j : ℝ)) * ξ j ω) • H j

/-- The expected number of active terms per step `μ = ∑ j, p j` (Section 2.2.2). -/
def expectedTermCount (p : ι → I) : ℝ :=
  ∑ j, (p j : ℝ)

/-- The SparSto coefficient variance proxy `Var_coeff[Ĥ] := ‖u⃗‖₁ = ∑ j, |u_j|`
(Section 3.2 `eq:variance_result` and Appendix A `theo:EstimatorVariance`). -/
noncomputable def coeffVarianceProxy (c : ι → ℝ) (p : ι → I) : ℝ :=
  ∑ j, |sparstoUVector c p j|

lemma coeffVarianceProxy_nonneg (c : ι → ℝ) (p : ι → I) :
    0 ≤ coeffVarianceProxy c p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- When every sampling probability is strictly positive (`0 < p_j ≤ 1`), each `u_j ≥ 0` and
`Var_coeff[Ĥ] = ∑ j, (1 / p_j - 1) c_j^2`. -/
theorem coeffVarianceProxy_eq_sum {c : ι → ℝ} {p : ι → I} (hp : ∀ j, 0 < (p j : ℝ)) :
    coeffVarianceProxy c p = ∑ j, (1 / (p j : ℝ) - 1) * (c j) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact abs_of_nonneg (sparstoUVector_nonneg (hp j))

/-- `Var_coeff[Ĥ] = 0` if and only if every term with nonzero coefficient is sampled
deterministically (`p_j = 1`) (Section 2.2.2). -/
theorem coeffVarianceProxy_eq_zero_iff {c : ι → ℝ} {p : ι → I} (hp : ∀ j, 0 < (p j : ℝ)) :
    coeffVarianceProxy c p = 0 ↔ ∀ j, c j = 0 ∨ p j = 1 := by
  rw [coeffVarianceProxy_eq_sum hp,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
      simpa [sparstoUVector] using sparstoUVector_nonneg (c := c) (hp j))]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with h1 | h2
    · right
      apply Subtype.ext
      have hpne : (p j : ℝ) ≠ 0 := (hp j).ne'
      have hdiv : 1 / (p j : ℝ) = 1 := sub_eq_zero.mp h1
      rw [div_eq_iff hpne] at hdiv
      change (p j : ℝ) = 1
      linarith
    · left
      exact sq_eq_zero_iff.mp h2
  · intro h j _
    rcases h j with hc | hp1
    · simp [hc]
    · simp [hp1]

/-- Increasing sampling probabilities cannot increase `Var_coeff[Ĥ]`. -/
theorem coeffVarianceProxy_anti {c : ι → ℝ} {p q : ι → I}
    (hp : ∀ j, 0 < (p j : ℝ)) (hpq : ∀ j, (p j : ℝ) ≤ (q j : ℝ)) :
    coeffVarianceProxy c q ≤ coeffVarianceProxy c p := by
  have hq : ∀ j, 0 < (q j : ℝ) := fun j ↦ lt_of_lt_of_le (hp j) (hpq j)
  rw [coeffVarianceProxy_eq_sum hp, coeffVarianceProxy_eq_sum hq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hinv : 1 / (q j : ℝ) ≤ 1 / (p j : ℝ) := one_div_le_one_div_of_le (hp j) (hpq j)
  nlinarith [sq_nonneg (c j)]

lemma expectedTermCount_nonneg (p : ι → I) : 0 ≤ expectedTermCount p :=
  Finset.sum_nonneg fun j _ ↦ (p j).2.1

/-- The expected term count satisfies `μ ≤ L`, with equality iff `p_j = 1` for all `j`
(Section 2.2.2). -/
theorem expectedTermCount_le_card (p : ι → I) :
    expectedTermCount p ≤ (Fintype.card ι : ℝ) := by
  calc
    expectedTermCount p
      ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (p j).2.2
    _ = (Fintype.card ι : ℝ) := by simp

theorem expectedTermCount_eq_card_iff (p : ι → I) :
    expectedTermCount p = (Fintype.card ι : ℝ) ↔ ∀ j, p j = 1 := by
  constructor
  · intro heq j
    have hdiff : ∑ k : ι, (1 - (p k : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change (Fintype.card ι : ℝ) - expectedTermCount p = 0
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sub_nonneg.mpr (p k).2.2)).mp hdiff
      j (Finset.mem_univ j)
    exact Subtype.ext (by change (p j : ℝ) = 1; linarith)
  · intro h
    simp [expectedTermCount, h]

/-- **Cauchy–Schwarz Optimality Lower Bound**: for any positive probability vector `p` with
expected term count `μ = ∑ j, p j > 0`,
`λ^2 / μ - ∑ j, c_j^2 ≤ Var_coeff[Ĥ]`.
This explains why proportional probabilities `p_j = α |c_j|` minimize `Var_coeff[Ĥ]` at fixed `μ`
(Section 2.2.2). -/
theorem coeffVarianceProxy_ge_cauchy_schwarz {c : ι → ℝ} {p : ι → I}
    (hp : ∀ j, 0 < (p j : ℝ)) (hμ : 0 < expectedTermCount p) :
    l1Norm c ^ 2 / expectedTermCount p - ∑ j, (c j) ^ 2 ≤ coeffVarianceProxy c p := by
  rw [coeffVarianceProxy_eq_sum hp]
  have hcs :
      l1Norm c ^ 2 ≤ expectedTermCount p * ∑ j, (c j) ^ 2 / (p j : ℝ) := by
    have hrew : l1Norm c = ∑ j, Real.sqrt (p j : ℝ) * (|c j| / Real.sqrt (p j : ℝ)) := by
      rw [l1Norm_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt (p j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
      field_simp [hsq]
    rw [hrew]
    have hbound := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : ι ↦ Real.sqrt (p j : ℝ)) (fun j : ι ↦ |c j| / Real.sqrt (p j : ℝ))
    have hleft : ∑ j : ι, Real.sqrt (p j : ℝ) ^ 2 = expectedTermCount p := by
      refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hp j).le
    have hright :
        ∑ j : ι, (|c j| / Real.sqrt (p j : ℝ)) ^ 2 = ∑ j, (c j) ^ 2 / (p j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, sq_abs, Real.sq_sqrt (hp j).le]
    rwa [hleft, hright] at hbound
  have hdiv : l1Norm c ^ 2 / expectedTermCount p ≤ ∑ j, (c j) ^ 2 / (p j : ℝ) :=
    (div_le_iff₀ hμ).mpr (by linarith)
  have hexpand :
      ∑ j, (1 / (p j : ℝ) - 1) * (c j) ^ 2 =
        (∑ j, (c j) ^ 2 / (p j : ℝ)) - ∑ j, (c j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- **SparSto Partition Formulas** (Section 2.2.2): when the index set is partitioned into a
deterministic subset `A` (`p_j = 1` for `j ∈ A`) and sampled complement `Aᶜ`
(`p_j = α |c_j|` with `α > 0` for `j ∉ A`),
`μ = |A| + α ∑_{j ∉ A} |c_j|` and `Var_coeff[Ĥ] = α⁻¹ ∑_{j ∉ A} |c_j| - ∑_{j ∉ A} c_j^2`. -/
theorem coeffVarianceProxy_partition [DecidableEq ι] {c : ι → ℝ} {p : ι → I}
    (A : Finset ι) {α : ℝ} (hα : 0 < α)
    (hpA : ∀ j ∈ A, p j = 1)
    (hpAc : ∀ j ∉ A, (p j : ℝ) = α * |c j|)
    (hcAc : ∀ j ∉ A, c j ≠ 0) :
    expectedTermCount p = (A.card : ℝ) + α * ∑ j ∈ Aᶜ, |c j| ∧
    coeffVarianceProxy c p = α⁻¹ * (∑ j ∈ Aᶜ, |c j|) - ∑ j ∈ Aᶜ, (c j) ^ 2 := by
  have hp_pos : ∀ j, 0 < (p j : ℝ) := by
    intro j
    by_cases hj : j ∈ A
    · rw [hpA j hj]; norm_num
    · rw [hpAc j hj]; exact mul_pos hα (abs_pos.mpr (hcAc j hj))
  constructor
  · rw [expectedTermCount, ← Finset.sum_add_sum_compl A]
    have h1 : ∑ j ∈ A, (p j : ℝ) = (A.card : ℝ) := by
      have : ∑ j ∈ A, (p j : ℝ) = ∑ _j ∈ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hpA j hj]
      simp [this]
    have h2 : ∑ j ∈ Aᶜ, (p j : ℝ) = α * ∑ j ∈ Aᶜ, |c j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hpAc j (Finset.mem_compl.mp hj)
    rw [h1, h2]
  · rw [coeffVarianceProxy_eq_sum hp_pos, ← Finset.sum_add_sum_compl A]
    have h1 : ∑ j ∈ A, (1 / (p j : ℝ) - 1) * (c j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hpA j hj]
    have h2 :
        ∑ j ∈ Aᶜ, (1 / (p j : ℝ) - 1) * (c j) ^ 2 =
          α⁻¹ * (∑ j ∈ Aᶜ, |c j|) - ∑ j ∈ Aᶜ, (c j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ∉ A := Finset.mem_compl.mp hj
      have habs : |c j| ≠ 0 := (abs_pos.mpr (hcAc j hj')).ne'
      rw [hpAc j hj', show (c j) ^ 2 = |c j| ^ 2 from (sq_abs (c j)).symm]
      field_simp [hα.ne', habs]
    rw [h1, zero_add, h2]

end SparStoDefs

/-! ### Private Helpers for Independent Bernoulli Random Variables -/

section BernoulliHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma bernoulli_integrable {X : Ω → ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    Integrable X P :=
  hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 p id)

private lemma bernoulli_integrable_mul_self {X : Ω → ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    Integrable (fun ω ↦ X ω * X ω) P :=
  hX.integrable_comp (f := fun x : ℝ ↦ x * x)
    (integrable_bernoulliMeasure (1 : ℝ) 0 p (fun x : ℝ ↦ x * x))

private lemma bernoulli_memLp_two {X : Ω → ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq hX.aemeasurable.aestronglyMeasurable]
  simpa only [sq] using bernoulli_integrable_mul_self hX

private lemma bernoulli_integral_mul_self {X : Ω → ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    ∫ ω, X ω * X ω ∂P = (p : ℝ) := by
  have hcomp : ∫ ω, X ω * X ω ∂P = ∫ x, x * x ∂bernoulliMeasure (1 : ℝ) 0 p :=
    hX.integral_comp (f := fun x : ℝ ↦ x * x) (by fun_prop)
  rw [hcomp, integral_bernoulliMeasure]
  simp

private lemma bernoulli_integral_mul_of_indep {X Y : Ω → ℝ} {p q : I}
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P)
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 q) P)
    (hXY : X ⟂ᵢ[P] Y) :
    ∫ ω, X ω * Y ω ∂P = (p : ℝ) * (q : ℝ) := by
  rw [hXY.integral_fun_mul_eq_mul_integral hX.aemeasurable.aestronglyMeasurable
    hY.aemeasurable.aestronglyMeasurable,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hY]

end BernoulliHelpers

/-! ### Theorem 3: Unbiasedness, Second Moment, Operator Variance, and Scalar Variance -/

section Theorem3

variable {Ω ι A : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- **Expected Term Count Identity** (Section 2.2.2): `𝔼[∑ j, ξ_j] = ∑ j, p_j = μ`. -/
theorem sparsto_expected_term_count (p : ι → I) (ξ : ι → Ω → ℝ)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ∫ ω, (∑ j, ξ j ω) ∂P = expectedTermCount p := by
  rw [integral_finsetSum _ (fun j _ ↦ bernoulli_integrable (hLaw j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw j)

/-- **Unbiasedness of the SparSto Estimator** (Section 2.2.2 and Appendix A `theo:EstimatorVariance`
L839): `𝔼[Ĥ] = H`. -/
theorem sparsto_expectation_eq [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A) (ξ : ι → Ω → ℝ)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ∫ ω, sparstoEstimator c p H ξ ω ∂P = hamiltonian c H := by
  have hrew : ∀ ω, sparstoEstimator c p H ξ ω =
      ∑ j, (ξ j ω) • ((c j / (p j : ℝ)) • H j) := by
    intro ω
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, smul_smul]
  simp_rw [hrew]
  rw [integral_finsetSum _ (fun j _ ↦ (bernoulli_integrable (hLaw j)).smul_const _),
    hamiltonian_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_const, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw j),
    smul_smul, mul_div_cancel₀ _ (hp j).ne']

/-- **Second Moment of the SparSto Estimator** (Appendix A `theo:EstimatorVariance` L840–841):
`𝔼[Ĥ^2] = ∑_i (c_i^2 / p_i) H_i^2 + ∑_{i ≠ j} c_i c_j H_i H_j`. -/
theorem sparsto_second_moment_eq [DecidableEq ι]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P =
      (∑ i, ((c i) ^ 2 / (p i : ℝ)) • (H i * H i)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (H i * H j) := by
  have hexpand : ∀ ω, (sparstoEstimator c p H ξ ω) ^ 2 =
      ∑ i, ∑ j, (ξ i ω * ξ j ω) • (((c i / (p i : ℝ)) * (c j / (p j : ℝ))) • (H i * H j)) := by
    intro ω
    rw [sq, sparstoEstimator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    ring
  have hint_prod : ∀ i j : ι, Integrable (fun ω ↦ ξ i ω * ξ j ω) P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact bernoulli_integrable_mul_self (hLaw i)
    · exact (hIndep.indepFun hij).integrable_mul
        (bernoulli_integrable (hLaw i)) (bernoulli_integrable (hLaw j))
  have hint_inner : ∀ i : ι,
      Integrable (fun ω ↦ ∑ j, (ξ i ω * ξ j ω) •
        (((c i / (p i : ℝ)) * (c j / (p j : ℝ))) • (H i * H j))) P := fun i ↦
    integrable_finsetSum _ fun j _ ↦ (hint_prod i j).smul_const _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ ↦ hint_inner i)]
  have hrow : ∀ i : ι,
      (∫ ω, ∑ j, (ξ i ω * ξ j ω) •
        (((c i / (p i : ℝ)) * (c j / (p j : ℝ))) • (H i * H j)) ∂P) =
      ((c i) ^ 2 / (p i : ℝ)) • (H i * H i) +
        ∑ j ∈ Finset.univ.erase i, (c i * c j) • (H i * H j) := by
    intro i
    rw [integral_finsetSum _ (fun j _ ↦ (hint_prod i j).smul_const _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [integral_smul_const, bernoulli_integral_mul_self (hLaw i), smul_smul]
      congr 1
      field_simp [(hp i).ne']
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [integral_smul_const,
        bernoulli_integral_mul_of_indep (hLaw i) (hLaw j) (hIndep.indepFun hij), smul_smul]
      congr 1
      field_simp [(hp i).ne', (hp j).ne']
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]

/-- **Exact Operator Variance Identity** (Appendix A `theo:EstimatorVariance` L845–847):
`𝔼[Ĥ^2] - H^2 = ∑_i (1 / p_i - 1) c_i^2 H_i^2`. -/
theorem sparsto_second_moment_sub_sq_eq
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    (∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2 =
      ∑ i, sparstoUVector c p i • (H i * H i) := by
  classical
  rw [sparsto_second_moment_eq c p hp H ξ hIndep hLaw]
  have hHsq : (hamiltonian c H) ^ 2 =
      (∑ i, (c i) ^ 2 • (H i * H i)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, (c i * c j) • (H i * H j) := by
    rw [sq, hamiltonian_eq_sum, Finset.sum_mul]
    have hsplit : ∀ i : ι,
        c i • H i * ∑ j, c j • H j =
          (c i) ^ 2 • (H i * H i) +
            ∑ j ∈ Finset.univ.erase i, (c i * c j) • (H i * H j) := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [smul_mul_smul_comm, sq]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_smul_comm]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
  rw [hHsq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul, sparstoUVector]
  congr 1
  field_simp [(hp i).ne']

/-- **Centered Operator Variance Identity**:
`𝔼[(Ĥ - H)^2] = 𝔼[Ĥ^2] - H^2 = ∑_i (1 / p_i - 1) c_i^2 H_i^2`. -/
theorem sparsto_operator_variance_eq [IsProbabilityMeasure P]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ∫ ω, (sparstoEstimator c p H ξ ω - hamiltonian c H) ^ 2 ∂P =
      ∑ i, sparstoUVector c p i • (H i * H i) := by
  classical
  have hint_est : Integrable (sparstoEstimator c p H ξ) P := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hrew : (fun ω ↦ ((c j / (p j : ℝ)) * ξ j ω) • H j) =
        (fun ω ↦ (ξ j ω) • ((c j / (p j : ℝ)) • H j)) := by
      funext ω; rw [mul_comm, smul_smul]
    rw [hrew]
    exact (bernoulli_integrable (hLaw j)).smul_const _
  have hint_sq : Integrable (fun ω ↦ (sparstoEstimator c p H ξ ω) ^ 2) P := by
    have hexpand : (fun ω ↦ (sparstoEstimator c p H ξ ω) ^ 2) =
        fun ω ↦ ∑ i, ∑ j, (ξ i ω * ξ j ω) •
          (((c i / (p i : ℝ)) * (c j / (p j : ℝ))) • (H i * H j)) := by
      funext ω
      rw [sq, sparstoEstimator, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hexpand]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      exact (bernoulli_integrable_mul_self (hLaw i)).smul_const _
    · exact ((hIndep.indepFun hij).integrable_mul
        (bernoulli_integrable (hLaw i)) (bernoulli_integrable (hLaw j))).smul_const _
  have hexp : ∀ ω, (sparstoEstimator c p H ξ ω - hamiltonian c H) ^ 2 =
      (sparstoEstimator c p H ξ ω) ^ 2 - sparstoEstimator c p H ξ ω * hamiltonian c H -
        hamiltonian c H * sparstoEstimator c p H ξ ω + (hamiltonian c H) ^ 2 := by
    intro ω
    rw [sq, sq, sq]
    noncomm_ring
  simp_rw [hexp]
  have h1 : Integrable (fun ω ↦ sparstoEstimator c p H ξ ω * hamiltonian c H) P :=
    hint_est.mul_const _
  have h2 : Integrable (fun ω ↦ hamiltonian c H * sparstoEstimator c p H ξ ω) P :=
    hint_est.const_mul _
  have h3 : Integrable (fun _ : Ω ↦ (hamiltonian c H) ^ 2) P := integrable_const _
  have h12 : Integrable (fun ω ↦
      (sparstoEstimator c p H ξ ω) ^ 2 - sparstoEstimator c p H ξ ω * hamiltonian c H) P :=
    hint_sq.sub h1
  have h123 : Integrable (fun ω ↦
      (sparstoEstimator c p H ξ ω) ^ 2 - sparstoEstimator c p H ξ ω * hamiltonian c H -
        hamiltonian c H * sparstoEstimator c p H ξ ω) P :=
    h12.sub h2
  have hmul_r : ∫ ω, sparstoEstimator c p H ξ ω * hamiltonian c H ∂P =
      (∫ ω, sparstoEstimator c p H ξ ω ∂P) * hamiltonian c H :=
    ((ContinuousLinearMap.mul ℝ A).flip (hamiltonian c H)).integral_comp_comm hint_est
  have hmul_l : ∫ ω, hamiltonian c H * sparstoEstimator c p H ξ ω ∂P =
      hamiltonian c H * ∫ ω, sparstoEstimator c p H ξ ω ∂P :=
    (ContinuousLinearMap.mul ℝ A (hamiltonian c H)).integral_comp_comm hint_est
  rw [integral_add h123 h3, integral_sub h12 h2, integral_sub hint_sq h1, hmul_r,
    hmul_l, integral_const, probReal_univ, one_smul,
    sparsto_expectation_eq c p hp H ξ hLaw]
  have hcancel :
      (∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) -
          hamiltonian c H * hamiltonian c H - hamiltonian c H * hamiltonian c H +
          (hamiltonian c H) ^ 2 =
        (∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2 := by
    rw [sq]
    abel
  rw [hcancel, sparsto_second_moment_sub_sq_eq c p hp H ξ hIndep hLaw]

/-- **Theorem 3 (Involutory / Pauli Case)** (`theo:MainEstimatorVariance` L506–523 and
`theo:EstimatorVariance` L819–849): when every term satisfies `H_i^2 = 1` (e.g., Pauli strings
or Hermitian unitaries), `𝔼[Ĥ^2] - H^2 = Var_coeff[Ĥ] • 1`. -/
theorem sparsto_operator_variance_eq_smul_one_of_sq_eq_one
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A)
    (hHsq : ∀ i, H i * H i = 1) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    (∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2 =
      coeffVarianceProxy c p • (1 : A) := by
  rw [sparsto_second_moment_sub_sq_eq c p hp H ξ hIndep hLaw, coeffVarianceProxy_eq_sum hp,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hHsq i, sparstoUVector]

/-- In any nontrivial `C*`-algebra with involutory terms (`H_i^2 = 1`), the operator norm of
`𝔼[Ĥ^2] - H^2` equals `Var_coeff[Ĥ]` exactly. -/
theorem norm_sparsto_operator_variance_eq_of_sq_eq_one
    [CStarAlgebra A] [Nontrivial A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A)
    (hHsq : ∀ i, H i * H i = 1) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ‖(∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2‖ =
      coeffVarianceProxy c p := by
  rw [sparsto_operator_variance_eq_smul_one_of_sq_eq_one c p hp H hHsq ξ hIndep hLaw,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (coeffVarianceProxy_nonneg c p),
    CStarRing.norm_one, mul_one]

/-- **Theorem 3 (General Normalized Terms `‖H_i‖ ≤ 1`)**: under the standing Section 2
normalization `‖H_i‖ ≤ 1` (without requiring `H_i^2 = 1`),
`‖𝔼[Ĥ^2] - H^2‖ ≤ Var_coeff[Ĥ] = ‖u⃗‖₁`. -/
theorem norm_sparsto_operator_variance_le
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (H : ι → A)
    (hHnorm : ∀ i, ‖H i‖ ≤ 1) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    ‖(∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2‖ ≤
      coeffVarianceProxy c p := by
  rw [sparsto_second_moment_sub_sq_eq c p hp H ξ hIndep hLaw, coeffVarianceProxy_eq_sum hp]
  calc
    ‖∑ i, sparstoUVector c p i • (H i * H i)‖
      ≤ ∑ i, ‖sparstoUVector c p i • (H i * H i)‖ := norm_sum_le _ _
    _ = ∑ i, sparstoUVector c p i * ‖H i * H i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sparstoUVector_nonneg (hp i))]
    _ ≤ ∑ i, sparstoUVector c p i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmul : ‖H i * H i‖ ≤ 1 := by
          calc
            ‖H i * H i‖ ≤ ‖H i‖ * ‖H i‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (hHnorm i) (hHnorm i) (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        exact mul_le_mul_of_nonneg_left hmul (sparstoUVector_nonneg (hp i))
    _ = ∑ i, (1 / (p i : ℝ) - 1) * (c i) ^ 2 := by
        simp [sparstoUVector]

/-- **Theorem 3 (Scalar Coefficient Variance Identity)** (`theo:MainEstimatorVariance` L516–525
and Appendix A L851): the variance of the scalar estimator `∑ j, (c_j / p_j) ξ_j` equals
`Var_coeff[Ĥ] = ‖u⃗‖₁` identically. -/
theorem sparsto_scalar_coeff_variance_eq [IsProbabilityMeasure P]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    variance (fun ω ↦ ∑ j, (c j / (p j : ℝ)) * ξ j ω) P = coeffVarianceProxy c p := by
  classical
  have hmem : ∀ j : ι, MemLp (fun ω ↦ (c j / (p j : ℝ)) * ξ j ω) 2 P := fun j ↦
    (bernoulli_memLp_two (hLaw j)).const_mul (c j / (p j : ℝ))
  have hsum :
      (fun ω ↦ ∑ j, (c j / (p j : ℝ)) * ξ j ω) =
        ∑ j : ι, (fun ω ↦ (c j / (p j : ℝ)) * ξ j ω) := by
    funext ω; simp
  rw [hsum, variance_sum hmem, coeffVarianceProxy_eq_sum hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (hmem i).aemeasurable, variance_const_mul,
      TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hLaw i)]
    field_simp [(hp i).ne']
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    have hind : (fun ω ↦ (c i / (p i : ℝ)) * ξ i ω) ⟂ᵢ[P]
        (fun ω ↦ (c j / (p j : ℝ)) * ξ j ω) :=
      (hIndep.indepFun hij).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
    exact hind.covariance_eq_zero (hmem i) (hmem j)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Mean, variance, and `L¹` deviation bound `𝔼[|λ̂ - λ|] ≤ √(Var_coeff[Ĥ])` for the stochastic
`ℓ₁`-norm estimator `λ̂(ω) = ∑ j, (|c j| / p j) ξ j ω`. -/
theorem sparsto_l1Norm_estimator_error_le [IsProbabilityMeasure P]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ)) (ξ : ι → Ω → ℝ)
    (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) :
    let lamHat : Ω → ℝ := fun ω ↦ ∑ j, (|c j| / (p j : ℝ)) * ξ j ω
    (∫ ω, lamHat ω ∂P = l1Norm c) ∧
    (variance lamHat P = coeffVarianceProxy c p) ∧
    (∫ ω, |lamHat ω - l1Norm c| ∂P ≤ Real.sqrt (coeffVarianceProxy c p)) := by
  intro lamHat
  have hmean : ∫ ω, lamHat ω ∂P = l1Norm c := by
    simpa [lamHat, sparstoEstimator, hamiltonian_eq_sum, l1Norm_eq_sum, smul_eq_mul] using
      sparsto_expectation_eq (fun j ↦ |c j|) p hp (fun _ ↦ (1 : ℝ)) ξ hLaw
  have hvar : variance lamHat P = coeffVarianceProxy c p := by
    have h := sparsto_scalar_coeff_variance_eq (fun j ↦ |c j|) p hp ξ hIndep hLaw
    have hproxy : coeffVarianceProxy (fun j ↦ |c j|) p = coeffVarianceProxy c p := by
      simp [coeffVarianceProxy, sparstoUVector, sq_abs]
    rwa [hproxy] at h
  have hmem : MemLp lamHat 2 P :=
    memLp_finsetSum _ fun j _ ↦ (bernoulli_memLp_two (hLaw j)).const_mul (|c j| / (p j : ℝ))
  have hmem_sub : MemLp (fun ω ↦ lamHat ω - l1Norm c) 2 P :=
    hmem.sub (memLp_const _)
  have hsq_eq : ∫ ω, (lamHat ω - l1Norm c) ^ 2 ∂P = coeffVarianceProxy c p := by
    rw [← hvar, variance_eq_integral hmem.aemeasurable, hmean]
  have hcs :
      (∫ ω, |lamHat ω - l1Norm c| ∂P) ^ 2 ≤ ∫ ω, (lamHat ω - l1Norm c) ^ 2 ∂P := by
    have hmem_abs : MemLp (fun ω ↦ |lamHat ω - l1Norm c|) 2 P := by
      simpa only [Real.norm_eq_abs] using hmem_sub.norm
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
      (Real.HolderConjugate.two_two)
      (ae_of_all P fun ω ↦ abs_nonneg (lamHat ω - l1Norm c))
      (ae_of_all P fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (by simpa using hmem_abs) (by simpa using (memLp_const (1 : ℝ)))
    have hmul : ∫ ω, |lamHat ω - l1Norm c| * 1 ∂P = ∫ ω, |lamHat ω - l1Norm c| ∂P := by
      simp
    have hone : (∫ ω, (1 : ℝ) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = 1 := by
      simp [probReal_univ]
    rw [hmul, hone, mul_one] at h1
    have hrhs :
        (∫ ω, |lamHat ω - l1Norm c| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, (lamHat ω - l1Norm c) ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrhs] at h1
    have hnonneg : 0 ≤ ∫ ω, |lamHat ω - l1Norm c| ∂P :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hsq_nonneg : 0 ≤ ∫ ω, (lamHat ω - l1Norm c) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hsq_nonneg, Real.sqrt_nonneg (∫ ω, (lamHat ω - l1Norm c) ^ 2 ∂P)]
  refine ⟨hmean, hvar, ?_⟩
  rw [hsq_eq] at hcs
  have hnonneg : 0 ≤ ∫ ω, |lamHat ω - l1Norm c| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  nlinarith [Real.sq_sqrt (coeffVarianceProxy_nonneg c p),
    Real.sqrt_nonneg (coeffVarianceProxy c p)]

end Theorem3

/-! ### State-Vector Error Bounds and Sparse QSVT Combined Scaling -/

section SparseQSVT

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Vector-State Mean-Squared Error Identity**: for Hermitian Hamiltonian terms `H_i`,
`𝔼[‖(Ĥ - H) ψ‖^2] = ∑_i (1 / p_i - 1) c_i^2 ‖H_i ψ‖^2`. -/
theorem sparsto_state_l2_error_eq [IsProbabilityMeasure P]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ))
    (H : ι → Matrix κ κ ℂ) (hHerm : ∀ i, (H i).IsHermitian)
    (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P)
    (ψ : EuclideanSpace ℂ κ) :
    ∫ ω, ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)
        (sparstoEstimator c p H ξ ω - hamiltonian c H) ψ‖ ^ 2 ∂P =
      ∑ i, sparstoUVector c p i *
        ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) ψ‖ ^ 2 := by
  classical
  -- Continuous `ℝ`-linear functional `M ↦ Re ⟨ψ, M ψ⟩`.
  let φ_lin : Matrix κ κ ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (inner ℂ ψ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ)).re
      map_add' := fun M N ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r M ↦ by
        have hr : r • M = (r : ℂ) • M := (Complex.coe_smul r M).symm
        rw [hr, map_smul]
        change (inner ℂ ψ ((r : ℂ) • Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ)).re = _
        rw [inner_smul_right, Complex.mul_re]
        simp }
  let φ : Matrix κ κ ℂ →L[ℝ] ℝ := φ_lin.toContinuousLinearMap
  have hnorm_sq : ∀ M : Matrix κ κ ℂ, M.IsHermitian →
      ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ‖ ^ 2 = φ (M * M) := by
    intro M hM
    change ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ‖ ^ 2 =
      (inner ℂ ψ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (M * M) ψ)).re
    rw [map_mul]
    change _ = (inner ℂ ψ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M
      (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ))).re
    have hadj :
        inner ℂ ψ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M
          (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ)) =
        inner ℂ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ)
          (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ) := by
      have hstar := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℂ) M
      rw [hM.eq] at hstar
      have hinner := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin M)
        (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ) ψ
      rw [← hstar] at hinner
      simpa only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]
        using hinner.symm
    rw [hadj, inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
  have hdiff_herm : ∀ ω, (sparstoEstimator c p H ξ ω - hamiltonian c H).IsHermitian := by
    intro ω
    have hH1 : (sparstoEstimator c p H ξ ω).IsHermitian := by
      rw [sparstoEstimator, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (hHerm j).eq]
    have hH2 : (hamiltonian c H).IsHermitian := by
      rw [hamiltonian_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (hHerm j).eq]
    exact hH1.sub hH2
  have hint_sq :
      Integrable (fun ω ↦ (sparstoEstimator c p H ξ ω - hamiltonian c H) ^ 2) P := by
    have hint_est : Integrable (sparstoEstimator c p H ξ) P := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hrew : (fun ω ↦ ((c j / (p j : ℝ)) * ξ j ω) • H j) =
          (fun ω ↦ (ξ j ω) • ((c j / (p j : ℝ)) • H j)) := by
        funext ω; rw [mul_comm, smul_smul]
      rw [hrew]
      exact (bernoulli_integrable (hLaw j)).smul_const _
    have hint_est_sq : Integrable (fun ω ↦ (sparstoEstimator c p H ξ ω) ^ 2) P := by
      have hexpand : (fun ω ↦ (sparstoEstimator c p H ξ ω) ^ 2) =
          fun ω ↦ ∑ i, ∑ j, (ξ i ω * ξ j ω) •
            (((c i / (p i : ℝ)) * (c j / (p j : ℝ))) • (H i * H j)) := by
        funext ω
        rw [sq, sparstoEstimator, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_smul_comm, smul_smul]; congr 1; ring
      rw [hexpand]
      refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        exact (bernoulli_integrable_mul_self (hLaw i)).smul_const _
      · exact ((hIndep.indepFun hij).integrable_mul
          (bernoulli_integrable (hLaw i)) (bernoulli_integrable (hLaw j))).smul_const _
    have hexp : (fun ω ↦ (sparstoEstimator c p H ξ ω - hamiltonian c H) ^ 2) =
        fun ω ↦ (sparstoEstimator c p H ξ ω) ^ 2 -
          sparstoEstimator c p H ξ ω * hamiltonian c H -
          hamiltonian c H * sparstoEstimator c p H ξ ω + (hamiltonian c H) ^ 2 := by
      funext ω; rw [sq, sq, sq]; noncomm_ring
    rw [hexp]
    exact ((hint_est_sq.sub (hint_est.mul_const _)).sub (hint_est.const_mul _)).add
      (integrable_const _)
  have hpoint :
      (fun ω ↦ ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)
        (sparstoEstimator c p H ξ ω - hamiltonian c H) ψ‖ ^ 2) =
      fun ω ↦ φ ((sparstoEstimator c p H ξ ω - hamiltonian c H) ^ 2) := by
    funext ω
    rw [hnorm_sq _ (hdiff_herm ω), sq]
  rw [hpoint, φ.integral_comp_comm hint_sq, sparsto_operator_variance_eq c p hp H ξ hIndep hLaw,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, hnorm_sq _ (hHerm i)]

/-- **Vector-State `L²` Error Bound** (Section 3.2 `eq:be_stochastic_scaling`):
under `‖H_i‖ ≤ 1`, `𝔼[‖(Ĥ - H) ψ‖^2] ≤ Var_coeff[Ĥ] ‖ψ‖^2`. -/
theorem sparsto_state_l2_error_le [IsProbabilityMeasure P]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ))
    (H : ι → Matrix κ κ ℂ) (hHerm : ∀ i, (H i).IsHermitian) (hNorm : ∀ i, ‖H i‖ ≤ 1)
    (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P)
    (ψ : EuclideanSpace ℂ κ) :
    ∫ ω, ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)
        (sparstoEstimator c p H ξ ω - hamiltonian c H) ψ‖ ^ 2 ∂P ≤
      coeffVarianceProxy c p * ‖ψ‖ ^ 2 := by
  rw [sparsto_state_l2_error_eq c p hp H hHerm ξ hIndep hLaw ψ, coeffVarianceProxy_eq_sum hp,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) ψ‖ ≤ ‖ψ‖ := by
    calc
      ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) ψ‖
        ≤ ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i)‖ * ‖ψ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖H i‖ * ‖ψ‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (hNorm i) (norm_nonneg ψ)
      _ = ‖ψ‖ := one_mul _
  have hsq : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact mul_le_mul_of_nonneg_left hsq (sparstoUVector_nonneg (hp i))

/-- **Vector-State `L¹` Error Scaling** (Section 3.2 `eq:be_stochastic_scaling`):
`𝔼[‖(Ĥ - H) ψ‖] ≤ √(Var_coeff[Ĥ]) ‖ψ‖`. -/
theorem sparsto_state_l1_error_le [IsProbabilityMeasure P]
    (c : ι → ℝ) (p : ι → I) (hp : ∀ j, 0 < (p j : ℝ))
    (H : ι → Matrix κ κ ℂ) (hHerm : ∀ i, (H i).IsHermitian) (hNorm : ∀ i, ‖H i‖ ≤ 1)
    (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P)
    (ψ : EuclideanSpace ℂ κ) :
    ∫ ω, ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)
        (sparstoEstimator c p H ξ ω - hamiltonian c H) ψ‖ ∂P ≤
      Real.sqrt (coeffVarianceProxy c p) * ‖ψ‖ := by
  let f : Ω → ℝ := fun ω ↦
    ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (sparstoEstimator c p H ξ ω - hamiltonian c H) ψ‖
  have hmem_est : MemLp (sparstoEstimator c p H ξ) 2 P := by
    refine memLp_finsetSum _ fun j _ ↦ ?_
    have hrew : (fun ω ↦ ((c j / (p j : ℝ)) * ξ j ω) • H j) =
        (fun ω ↦ (ξ j ω) • ((c j / (p j : ℝ)) • H j)) := by
      funext ω; rw [mul_comm, smul_smul]
    rw [hrew]
    let L : ℝ →L[ℝ] Matrix κ κ ℂ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((c j / (p j : ℝ)) • H j)
    exact L.comp_memLp' (bernoulli_memLp_two (hLaw j))
  have hmem_diff : MemLp (fun ω ↦ sparstoEstimator c p H ξ ω - hamiltonian c H) 2 P :=
    hmem_est.sub (memLp_const _)
  let ev : Matrix κ κ ℂ →L[ℝ] EuclideanSpace ℂ κ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ
        map_add' := fun M N ↦ by simp [map_add]
        map_smul' := fun r M ↦ by
          have hr : r • M = (r : ℂ) • M := (Complex.coe_smul r M).symm
          rw [hr, map_smul]
          change (r : ℂ) • Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ =
            r • Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M ψ
          rw [Complex.coe_smul] }
  have hmem_f : MemLp f 2 P := (ev.comp_memLp' hmem_diff).norm
  have hcs : (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
      (Real.HolderConjugate.two_two)
      (ae_of_all P fun ω ↦ norm_nonneg _)
      (ae_of_all P fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (by simpa using hmem_f) (by simpa using (memLp_const (1 : ℝ)))
    have hmul : ∫ ω, f ω * 1 ∂P = ∫ ω, f ω ∂P := by simp
    have hone : (∫ ω, (1 : ℝ) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = 1 := by simp [probReal_univ]
    rw [hmul, hone, mul_one] at h1
    have hrhs : (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrhs] at h1
    have hf0 : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    have hsq0 : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hsq0, Real.sqrt_nonneg (∫ ω, (f ω) ^ 2 ∂P)]
  have hl2 := sparsto_state_l2_error_le c p hp H hHerm hNorm ξ hIndep hLaw ψ
  have hf0 : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have htarget : 0 ≤ Real.sqrt (coeffVarianceProxy c p) * ‖ψ‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq_bound : (∫ ω, f ω ∂P) ^ 2 ≤ (Real.sqrt (coeffVarianceProxy c p) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (coeffVarianceProxy_nonneg c p)]
    exact hcs.trans hl2
  nlinarith

/-- **Sparse QSVT Total Error Scaling** (Section 3.2 `eq:sparse_qsvt_total_error`):
combining Theorem 2 (`qsvt_total_error_bound`) with a stochastic block-encoding bound
`‖U - U'‖ ≤ C √(Var_coeff[Ĥ])` (`eq:be_stochastic_scaling`) yields
`‖F - U_φ(U')‖ ≤ C d √(Var_coeff[Ĥ]) + ε_poly`. -/
theorem sparse_qsvt_total_error_bound {A : Type*} [CStarAlgebra A]
    {P Q U U' F : A} {c : ι → ℝ} {p : ι → I} {C ε_poly : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary A) (hU' : U' ∈ unitary A)
    (d : ℕ) (φ : Fin d → ℝ)
    (hpoly : ‖F - qsvtSequence P Q U d φ‖ ≤ ε_poly)
    (hBE : ‖U - U'‖ ≤ C * Real.sqrt (coeffVarianceProxy c p)) :
    ‖F - qsvtSequence P Q U' d φ‖ ≤
      C * (d : ℝ) * Real.sqrt (coeffVarianceProxy c p) + ε_poly := by
  have h1 := qsvt_total_error_bound hP hQ hU hU' d φ hpoly
  have h2 : (d : ℝ) * ‖U - U'‖ ≤ (d : ℝ) * (C * Real.sqrt (coeffVarianceProxy c p)) :=
    mul_le_mul_of_nonneg_left hBE (Nat.cast_nonneg d)
  linarith

end SparseQSVT

/-! ### Counterexample for Non-Involutory Terms and Joint Non-Vacuity Witness -/

section SparStoWitnesses

/-- Concrete counterexample showing that the Appendix A identity
`𝔼[Ĥ^2] - H^2 = Var_coeff[Ĥ] • I` (`main.tex:845–847`) requires `H_i^2 = I` and fails for
general Hermitian contractions satisfying the standing Section 2 normalization `‖H_i‖ ≤ 1`:
with `H_0 = (1/2) I`, `c_0 = 1`, `p_0 = 1/2`, we have
`𝔼[Ĥ^2] - H^2 = (1/4) I ≠ I = Var_coeff[Ĥ] • I`. -/
theorem sparsto_operator_variance_ne_coeffVarianceProxy_smul_one :
    let p : Fin 1 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 1 → ℝ) := Measure.pi (fun j ↦ bernoulliMeasure (1 : ℝ) 0 (p j))
    let ξ : Fin 1 → (Fin 1 → ℝ) → ℝ := fun j ω ↦ ω j
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let H : Fin 1 → Matrix Bool Bool ℂ := fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
    IsProbabilityMeasure P ∧
    (∀ j, 0 < (p j : ℝ)) ∧
    iIndepFun ξ P ∧
    (∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) ∧
    (∀ j, (H j).IsHermitian) ∧
    (∀ j, ‖H j‖ ≤ 1) ∧
    (∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2 ≠
      coeffVarianceProxy c p • (1 : Matrix Bool Bool ℂ) := by
  intro p P ξ c H
  have hProb : IsProbabilityMeasure P := inferInstance
  have hp : ∀ j, 0 < (p j : ℝ) := fun _ ↦ by norm_num [p]
  have hIndep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hHerm : ∀ j, (H j).IsHermitian := by
    intro j
    rw [Matrix.IsHermitian]
    simp [H]
  have hNorm : ∀ j, ‖H j‖ ≤ 1 := by
    intro j
    simp only [H, norm_smul, Complex.norm_real, Real.norm_eq_abs, CStarRing.norm_one, mul_one]
    norm_num
  refine ⟨hProb, hp, hIndep, hLaw, hHerm, hNorm, ?_⟩
  rw [sparsto_second_moment_sub_sq_eq c p hp H ξ hIndep hLaw, coeffVarianceProxy_eq_sum hp]
  intro heq
  have hentry := congr_fun (congr_fun heq false) false
  simp only [Fin.sum_univ_one, sparstoUVector, H, c, p, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, smul_eq_mul,
    Complex.real_smul] at hentry
  norm_num at hentry

/-- Unconditional joint non-vacuity witness for Theorem 3 (`sparsto_expectation_eq`,
`sparsto_second_moment_eq`, `sparsto_operator_variance_eq_smul_one_of_sq_eq_one`,
`sparsto_scalar_coeff_variance_eq`) on a 3-term noncommuting Pauli Hamiltonian
`H = (1/2) X + (1/3) Z + (1/6) I` with inhomogeneous sampling probabilities `p = (1, 1/2, 1/4)`. -/
theorem sparsto_nonvacuity_witness :
    let p : Fin 3 → I :=
      ![⟨1, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 4, by norm_num, by norm_num⟩]
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun j ↦ bernoulliMeasure (1 : ℝ) 0 (p j))
    let ξ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω j
    let c : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let H : Fin 3 → Matrix Bool Bool ℂ := ![Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ, 1]
    IsProbabilityMeasure P ∧
    (∀ j, 0 < (p j : ℝ)) ∧
    iIndepFun ξ P ∧
    (∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P) ∧
    (∀ j, (H j).IsHermitian) ∧
    (∀ j, H j * H j = 1) ∧
    expectedTermCount p = 7 / 4 ∧
    coeffVarianceProxy c p = 7 / 36 ∧
    (∫ ω, sparstoEstimator c p H ξ ω ∂P = hamiltonian c H) ∧
    ((∫ ω, (sparstoEstimator c p H ξ ω) ^ 2 ∂P) - (hamiltonian c H) ^ 2 =
      coeffVarianceProxy c p • (1 : Matrix Bool Bool ℂ)) := by
  intro p P ξ c H
  have hProb : IsProbabilityMeasure P := inferInstance
  have hp : ∀ j, 0 < (p j : ℝ) := fun j ↦ by
    fin_cases j <;> norm_num [p]
  have hIndep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw : ∀ j, HasLaw (ξ j) (bernoulliMeasure (1 : ℝ) 0 (p j)) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hHerm : ∀ j, (H j).IsHermitian := fun j ↦ by
    fin_cases j
    · exact Cslib.Quantum.pauliX_isHermitian
    · exact Cslib.Quantum.pauliZ_isHermitian
    · exact Matrix.isHermitian_one
  have hSq : ∀ j, H j * H j = 1 := fun j ↦ by
    fin_cases j
    · exact Cslib.Quantum.pauliX_mul_self
    · exact Cslib.Quantum.pauliZ_mul_self
    · exact Matrix.mul_one 1
  have hmu : expectedTermCount p = 7 / 4 := by
    simp [expectedTermCount, Fin.sum_univ_three, p]
    norm_num
  have hvar : coeffVarianceProxy c p = 7 / 36 := by
    rw [coeffVarianceProxy_eq_sum hp]
    simp [Fin.sum_univ_three, c, p]
    norm_num
  exact ⟨hProb, hp, hIndep, hLaw, hHerm, hSq, hmu, hvar,
    sparsto_expectation_eq c p hp H ξ hLaw,
    sparsto_operator_variance_eq_smul_one_of_sq_eq_one c p hp H hSq ξ hIndep hLaw⟩

end SparStoWitnesses

end Papers.arxiv_2604_07448
