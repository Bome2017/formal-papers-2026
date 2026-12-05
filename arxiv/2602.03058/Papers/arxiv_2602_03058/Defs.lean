module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Probability.Distributions.GaussianMixture.Basic

/-!
# Definitions and Algebraic Preliminaries for Sums of Exponentials (`arXiv:2602.03058`)

This module formalizes the foundational definitions, canonical probability-measure carriers,
complete homogeneous symmetric (CHS) polynomial probabilistic representation, special functions,
and auxiliary kernels from Sections 1–4 of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

## Main definitions

* `Papers.arxiv_2602_03058.iidExpMeasure`: the product probability measure of `n` independent
  standard exponential random variables `Exp(1)` on `Fin n → ℝ`.
* `Papers.arxiv_2602_03058.expLinearComb`: the weighted sum `S_x(ω) = ∑ j, x_j ω_j`.
* `Papers.arxiv_2602_03058.expLinearCombMoment`: the `p`-th absolute moment `𝔼|S_x|^p`.
* `Papers.arxiv_2602_03058.expLinearCombLpNorm`: the `L_p` quasi-norm `(𝔼|S_x|^p)^(1/p)`.
* `Papers.arxiv_2602_03058.stdGaussianLpNorm`: the standard Gaussian `L_p` quasi-norm `‖G‖_p`.
* `Papers.arxiv_2602_03058.psiSpecialFun` and `Papers.arxiv_2602_03058.ratioSpecialFun`:
  the Gamma-ratio special functions `Ψ_β(x)` and `R_β(x)` from Lemma 10.
* `Papers.arxiv_2602_03058.lowMomentMp`: the non-negative coefficient moment functional
  `M_p(x_1, …, x_n) = 𝔼[(∑ j, √(x_j) ℰ_j)^p]` from `(4)`.
* `Papers.arxiv_2602_03058.taylorRemainderQk`, `Papers.arxiv_2602_03058.integralConstCp`,
  `Papers.arxiv_2602_03058.expRemainderFk`, and `Papers.arxiv_2602_03058.laplaceProdP`:
  the exponential Taylor remainder `Q_k`, normalizing constant `C_p`, averaged kernel `F_k`,
  and Laplace transform product `P(x)` from Section 3.

## Main results

* `Papers.arxiv_2602_03058.stdGaussianAbsMoment_mul_sub_one`: the Gaussian moment recurrence
  `(p - 1) 𝔼|G|^(p - 2) = 𝔼|G|^p` for `p ≥ 2` (`exps-moments.tex:493`).
* `Papers.arxiv_2602_03058.integral_expLinearComb_eq_sum`: `𝔼[S_x] = ∑ j, x_j`.
* `Papers.arxiv_2602_03058.variance_expLinearComb`: `Var(S_x) = ∑ j, x_j^2`.
* `Papers.arxiv_2602_03058.chsPoly_eq_expLinearComb_pow_moment`: the probabilistic representation
  of complete homogeneous symmetric polynomials (`exps-moments.tex:163`),
  `h_ℓ(x_1, …, x_n) = (1 / ℓ!) 𝔼[(∑ j, x_j ℰ_j)^ℓ]`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set Finset

namespace Papers.arxiv_2602_03058

/-! ### 1. Canonical product measure of i.i.d. standard exponentials and linear combinations -/

/-- The canonical joint distribution of `n` independent standard exponential (`Exp(1)`) random
variables on `Fin n → ℝ` (`exps-moments.tex:136`). -/
noncomputable def iidExpMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ expMeasure 1)

theorem iidExpMeasure_def (n : ℕ) :
    iidExpMeasure n = Measure.pi (fun _ : Fin n ↦ expMeasure 1) := by rfl

scoped instance instIsProbabilityMeasureExpMeasureOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

instance instIsProbabilityMeasureIidExpMeasure (n : ℕ) :
    IsProbabilityMeasure (iidExpMeasure n) := by
  rw [iidExpMeasure_def]
  infer_instance

/-- The weighted linear combination `S_x(ω) = ∑_{j=1}^n x_j ω_j` of `n` standard exponential
coordinates (`exps-moments.tex:250`). -/
def expLinearComb {n : ℕ} (x : Fin n → ℝ) (ω : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j * ω j

@[simp]
theorem expLinearComb_apply {n : ℕ} (x : Fin n → ℝ) (ω : Fin n → ℝ) :
    expLinearComb x ω = ∑ j : Fin n, x j * ω j := by rfl

theorem expLinearComb_def {n : ℕ} (x : Fin n → ℝ) :
    expLinearComb x = fun ω : Fin n → ℝ ↦ ∑ j : Fin n, x j * ω j := by rfl

@[simp]
theorem expLinearComb_zero (n : ℕ) :
    expLinearComb (0 : Fin n → ℝ) = 0 := by
  ext ω
  simp [expLinearComb]

theorem expLinearComb_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (ω : Fin n → ℝ) :
    expLinearComb (c • x) ω = c * expLinearComb x ω := by
  simp only [expLinearComb_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

@[fun_prop]
theorem continuous_expLinearComb {n : ℕ} (x : Fin n → ℝ) :
    Continuous (expLinearComb x) := by
  unfold expLinearComb
  fun_prop

@[fun_prop]
theorem measurable_expLinearComb {n : ℕ} (x : Fin n → ℝ) :
    Measurable (expLinearComb x) :=
  (continuous_expLinearComb x).measurable

/-- The `p`-th absolute moment `𝔼|S_x|^p` of the weighted sum `S_x = ∑_{j=1}^n x_j ℰ_j`
(`exps-moments.tex:126, 173`). -/
noncomputable def expLinearCombMoment {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ ω, |expLinearComb x ω| ^ p ∂iidExpMeasure n

theorem expLinearCombMoment_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    expLinearCombMoment p x = ∫ ω, |expLinearComb x ω| ^ p ∂iidExpMeasure n := by rfl

@[simp]
theorem expLinearCombMoment_zero_exponent {n : ℕ} (x : Fin n → ℝ) :
    expLinearCombMoment 0 x = 1 := by
  simp [expLinearCombMoment]

theorem expLinearCombMoment_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    0 ≤ expLinearCombMoment p x :=
  integral_nonneg (fun _ ↦ rpow_nonneg (abs_nonneg _) p)

theorem expLinearCombMoment_smul {n : ℕ} (p : ℝ) (c : ℝ) (x : Fin n → ℝ) :
    expLinearCombMoment p (c • x) = |c| ^ p * expLinearCombMoment p x := by
  simp only [expLinearCombMoment_def, expLinearComb_smul, abs_mul,
    mul_rpow (abs_nonneg c) (abs_nonneg _), integral_const_mul]

/-- The `L_p` quasi-norm `‖S_x‖_p = (𝔼|S_x|^p)^(1/p)` of `S_x = ∑_{j=1}^n x_j ℰ_j`
(`exps-moments.tex:126, 183`). -/
noncomputable def expLinearCombLpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (expLinearCombMoment p x) ^ (1 / p)

theorem expLinearCombLpNorm_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    expLinearCombLpNorm p x = (expLinearCombMoment p x) ^ (1 / p) := by rfl

theorem expLinearCombLpNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    0 ≤ expLinearCombLpNorm p x :=
  rpow_nonneg (expLinearCombMoment_nonneg p x) (1 / p)

theorem expLinearCombLpNorm_smul {n : ℕ} {p : ℝ} (hp : p ≠ 0) (c : ℝ) (x : Fin n → ℝ) :
    expLinearCombLpNorm p (c • x) = |c| * expLinearCombLpNorm p x := by
  rw [expLinearCombLpNorm_def, expLinearCombMoment_smul,
    mul_rpow (rpow_nonneg (abs_nonneg c) p) (expLinearCombMoment_nonneg p x),
    ← rpow_mul (abs_nonneg c), mul_one_div_cancel hp, rpow_one, ← expLinearCombLpNorm_def]

/-! ### 2. Standard Gaussian moments and recurrence -/

/-- The `L_p` quasi-norm `‖G‖_p = (𝔼|G|^p)^(1/p)` of a standard Gaussian random variable
`G ~ N(0, 1)` (`exps-moments.tex:126, 183`). -/
noncomputable def stdGaussianLpNorm (p : ℝ) : ℝ :=
  (stdGaussianAbsMoment p) ^ (1 / p)

theorem stdGaussianLpNorm_def (p : ℝ) :
    stdGaussianLpNorm p = (stdGaussianAbsMoment p) ^ (1 / p) := by rfl

theorem stdGaussianLpNorm_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < stdGaussianLpNorm p :=
  rpow_pos_of_pos (stdGaussianAbsMoment_pos hp) (1 / p)

@[scoped simp]
theorem stdGaussianAbsMoment_zero :
    stdGaussianAbsMoment 0 = 1 := by
  simp [stdGaussianAbsMoment_def]

/-- The standard Gaussian moment recurrence `(p - 1) 𝔼|G|^(p - 2) = 𝔼|G|^p` for `p ≥ 2`
(`exps-moments.tex:493, 541`). -/
theorem stdGaussianAbsMoment_mul_sub_one {p : ℝ} (hp : 2 ≤ p) :
    (p - 1) * stdGaussianAbsMoment (p - 2) = stdGaussianAbsMoment p := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hpos : (p - 1) / 2 ≠ 0 := by linarith
  rw [stdGaussianAbsMoment_eq_gamma hp2, stdGaussianAbsMoment_eq_gamma hp0]
  have harg : (p + 1) / 2 = (p - 1) / 2 + 1 := by ring
  have hpow : (2 : ℝ) ^ (p / 2) = 2 * (2 : ℝ) ^ ((p - 2) / 2) := by
    have : p / 2 = 1 + (p - 2) / 2 := by ring
    rw [this, rpow_add zero_lt_two, rpow_one]
  have hsub : (p - 2 + 1) / 2 = (p - 1) / 2 := by ring
  rw [hsub, harg, Real.Gamma_add_one hpos, hpow]
  ring

@[scoped simp]
theorem stdGaussianAbsMoment_two :
    stdGaussianAbsMoment 2 = 1 := by
  have h := stdGaussianAbsMoment_mul_sub_one (p := 2) le_rfl
  norm_num [stdGaussianAbsMoment_zero] at h
  exact h.symm

@[simp]
theorem stdGaussianLpNorm_two :
    stdGaussianLpNorm 2 = 1 := by
  simp [stdGaussianLpNorm_def]

/-! ### 3. Coordinate expectations and complete homogeneous symmetric (CHS) polynomials -/

/-- Under `iidExpMeasure n`, each coordinate `ω ↦ ω j` has law `expMeasure 1`. -/
theorem hasLaw_eval_iidExpMeasure {n : ℕ} (j : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω j) (expMeasure 1) (iidExpMeasure n) where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  map_eq := by
    rw [iidExpMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).map_eq

/-- Under `iidExpMeasure n`, the coordinate projections `j ↦ (ω ↦ ω j)` are mutually independent. -/
theorem iIndepFun_eval_iidExpMeasure (n : ℕ) :
    iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ ω j) (iidExpMeasure n) := by
  rw [iidExpMeasure_def]
  exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Under `iidExpMeasure n`, almost every sample vector has strictly positive coordinates. -/
theorem ae_forall_pos_iidExpMeasure (n : ℕ) :
    ∀ᵐ ω ∂iidExpMeasure n, ∀ j : Fin n, 0 < ω j := by
  rw [eventually_all]
  intro j
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_iidExpMeasure j)

/-- For any tuple of exponents `γ : Fin n → ℕ`, the product moment under `iidExpMeasure n`
factorizes into the product of factorials `∏ j, (γ j)!`. -/
theorem integral_prod_pow_iidExpMeasure {n : ℕ} (γ : Fin n → ℕ) :
    (∫ ω, (∏ j : Fin n, ω j ^ γ j) ∂iidExpMeasure n) =
      ∏ j : Fin n, ((γ j).factorial : ℝ) := by
  rw [iidExpMeasure_def]
  have hpi := integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ expMeasure 1)
    (f := fun j x ↦ x ^ γ j)
  rw [hpi]
  refine Finset.prod_congr rfl (fun j _ ↦ ?_)
  simp [TauCeti.Probability.integral_pow_expMeasure (r := 1) zero_lt_one]

/-- Every monomial `ω ↦ ∏ j, ω j ^ γ j` is integrable under `iidExpMeasure n`. -/
theorem integrable_prod_pow_iidExpMeasure {n : ℕ} (γ : Fin n → ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ ∏ j : Fin n, ω j ^ γ j) (iidExpMeasure n) := by
  rw [iidExpMeasure_def]
  exact Integrable.fintype_prod (μ := fun _ : Fin n ↦ expMeasure 1) (f := fun j x ↦ x ^ γ j)
    (fun j ↦ TauCeti.Probability.integrable_pow_expMeasure zero_lt_one (γ j))

/-- For every `ℓ : ℕ`, `(S_x)^ℓ` is integrable under `iidExpMeasure n`. -/
theorem integrable_pow_expLinearComb {n : ℕ} (x : Fin n → ℝ) (ℓ : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ (expLinearComb x ω) ^ ℓ) (iidExpMeasure n) := by
  have h_eq : (fun ω : Fin n → ℝ ↦ (expLinearComb x ω) ^ ℓ) =
      fun ω : Fin n → ℝ ↦
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) ℓ,
          ((Nat.multinomial Finset.univ γ : ℝ) * ∏ j : Fin n, x j ^ γ j) *
            ∏ j : Fin n, ω j ^ γ j := by
    ext ω
    rw [expLinearComb_apply, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ ↦ mul_pow (x j) (ω j) (γ j))
  rw [h_eq]
  exact integrable_finsetSum _ (fun γ _ ↦
    (integrable_prod_pow_iidExpMeasure γ).const_mul _)

/-- The mean of `S_x = ∑_{j=1}^n x_j ℰ_j` is `∑_{j=1}^n x_j`. -/
theorem integral_expLinearComb_eq_sum {n : ℕ} (x : Fin n → ℝ) :
    (∫ ω, expLinearComb x ω ∂iidExpMeasure n) = ∑ j : Fin n, x j := by
  have h1 : ∀ j : Fin n, Integrable (fun ω : Fin n → ℝ ↦ x j * ω j) (iidExpMeasure n) := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
    have hj : Integrable (fun ω : Fin n → ℝ ↦ ω j) (iidExpMeasure n) := by
      rw [iidExpMeasure_def]
      exact (hmp.integrable_comp_of_integrable
        (by simpa using TauCeti.Probability.integrable_pow_expMeasure (r := 1) zero_lt_one 1))
    exact hj.const_mul (x j)
  simp only [expLinearComb_def]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ h1 j)]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_const_mul]
  have hid : (∫ ω, ω j ∂iidExpMeasure n) = ∫ x, x ∂expMeasure 1 :=
    (hasLaw_eval_iidExpMeasure (n := n) j).integral_eq
  have hexp := TauCeti.Probability.integral_id_expMeasure (r := 1) zero_lt_one
  simp only [inv_one] at hexp
  rw [hid, hexp, mul_one]

/-- The variance of `S_x = ∑_{j=1}^n x_j ℰ_j` is `∑_{j=1}^n x_j^2` (`exps-moments.tex:136, 183`). -/
theorem variance_expLinearComb {n : ℕ} (x : Fin n → ℝ) :
    variance (expLinearComb x) (iidExpMeasure n) = ∑ j : Fin n, (x j) ^ 2 := by
  have hmem : ∀ j : Fin n, MemLp (fun ω : Fin n → ℝ ↦ x j * ω j) 2 (iidExpMeasure n) := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
    have hj : MemLp (fun ω : Fin n → ℝ ↦ ω j) 2 (iidExpMeasure n) := by
      rw [iidExpMeasure_def]
      exact (TauCeti.Probability.memLp_id_expMeasure (r := 1) zero_lt_one).comp_measurePreserving
        hmp
    exact hj.const_mul (x j)
  have hindep : iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ x j * ω j) (iidExpMeasure n) :=
    (iIndepFun_eval_iidExpMeasure n).comp (fun j t ↦ x j * t) (fun _ ↦ measurable_const_mul _)
  have hvar := IndepFun.variance_sum (μ := iidExpMeasure n) (s := Finset.univ)
    (X := fun (j : Fin n) (ω : Fin n → ℝ) ↦ x j * ω j)
    (fun j _ ↦ hmem j) (fun i _ j _ hij ↦ hindep.indepFun hij)
  have hsum_eq : (∑ j ∈ Finset.univ, fun ω : Fin n → ℝ ↦ x j * ω j) = expLinearComb x := by
    ext ω
    simp [expLinearComb_apply]
  rw [hsum_eq] at hvar
  rw [hvar]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [variance_const_mul]
  have hlaw := hasLaw_eval_iidExpMeasure (n := n) j
  have hvj : variance (fun ω : Fin n → ℝ ↦ ω j) (iidExpMeasure n) = variance id (expMeasure 1) := by
    rw [← hlaw.map_eq, variance_map aemeasurable_id hlaw.aemeasurable]
    rfl
  rw [hvj, TauCeti.Probability.variance_id_expMeasure (r := 1) zero_lt_one]
  norm_num

/-- **Probabilistic representation of complete homogeneous symmetric (CHS) polynomials**
(`exps-moments.tex:163`):
for every `n : ℕ`, `x : Fin n → ℝ`, and degree `ℓ : ℕ`,
`h_ℓ(x_1, …, x_n) = (1 / ℓ!) 𝔼[(∑_{j=1}^n x_j ℰ_j)^ℓ]`. -/
theorem chsPoly_eq_expLinearComb_pow_moment {n : ℕ} (x : Fin n → ℝ) (ℓ : ℕ) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) ℝ ℓ) =
      (1 / (ℓ.factorial : ℝ)) * ∫ ω, (expLinearComb x ω) ^ ℓ ∂iidExpMeasure n := by
  have h_expand : (fun ω : Fin n → ℝ ↦ (expLinearComb x ω) ^ ℓ) =
      fun ω : Fin n → ℝ ↦
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) ℓ,
          ((Nat.multinomial Finset.univ γ : ℝ) * ∏ j : Fin n, x j ^ γ j) *
            ∏ j : Fin n, ω j ^ γ j := by
    ext ω
    rw [expLinearComb_apply, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ ↦ mul_pow (x j) (ω j) (γ j))
  rw [h_expand, integral_finsetSum _ (fun γ _ ↦
    (integrable_prod_pow_iidExpMeasure γ).const_mul _)]
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ hγ ↦ ?_)
  rw [integral_const_mul, integral_prod_pow_iidExpMeasure, map_prod]
  simp only [MvPolynomial.eval_pow, MvPolynomial.eval_X]
  have hsum : ∑ j : Fin n, γ j = ℓ := (Finset.mem_piAntidiag.mp hγ).1
  have hmult_nat : Nat.multinomial Finset.univ γ * ∏ j : Fin n, (γ j).factorial = ℓ.factorial := by
    rw [mul_comm, ← hsum]
    exact Nat.multinomial_spec Finset.univ γ
  have hmult : (Nat.multinomial Finset.univ γ : ℝ) * ∏ j : Fin n, ((γ j).factorial : ℝ) =
      (ℓ.factorial : ℝ) := by
    exact_mod_cast hmult_nat
  have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  calc
    ∏ j : Fin n, x j ^ γ j
      = (1 / (ℓ.factorial : ℝ)) * ((ℓ.factorial : ℝ) * ∏ j : Fin n, x j ^ γ j) := by
          field_simp [hfac_ne]
    _ = (1 / (ℓ.factorial : ℝ)) *
          (((Nat.multinomial Finset.univ γ : ℝ) * ∏ j : Fin n, x j ^ γ j) *
            ∏ j : Fin n, ((γ j).factorial : ℝ)) := by
          rw [← hmult]
          ring

/-- Even-degree CHS polynomials equal `(1 / (2m)!) 𝔼|S_x|^(2m)` (`exps-moments.tex:163`). -/
theorem chsPoly_even_eq_expLinearCombMoment {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) ℝ (2 * m)) =
      (1 / ((2 * m).factorial : ℝ)) * expLinearCombMoment ((2 * m : ℕ) : ℝ) x := by
  rw [chsPoly_eq_expLinearComb_pow_moment, expLinearCombMoment_def]
  congr 2
  ext ω
  rw [rpow_natCast, Even.pow_abs (even_two_mul m)]

theorem chsPoly_even_nonneg {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :
    0 ≤ MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) ℝ (2 * m)) := by
  rw [chsPoly_even_eq_expLinearCombMoment]
  exact mul_nonneg (by positivity) (expLinearCombMoment_nonneg _ _)

/-! ### 4. Special functions `Ψ_β(x)` and `R_β(x)` from Section 2.2 -/

/-- The Gamma-ratio special function
`Ψ_β(x) = Γ(x + β + 1/2) / (x^β Γ(x + 1/2))` from Lemma 10 (,
`exps-moments.tex:367`). -/
noncomputable def psiSpecialFun (β x : ℝ) : ℝ :=
  Real.Gamma (x + β + 1 / 2) / (x ^ β * Real.Gamma (x + 1 / 2))

theorem psiSpecialFun_def (β x : ℝ) :
    psiSpecialFun β x = Real.Gamma (x + β + 1 / 2) / (x ^ β * Real.Gamma (x + 1 / 2)) := by rfl

@[simp]
theorem psiSpecialFun_zero_left {x : ℝ} (hx : 0 < x) :
    psiSpecialFun 0 x = 1 := by
  have hpos : 0 < x + 1 / 2 := by linarith
  have hne : Real.Gamma (x + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [psiSpecialFun_def, add_zero, rpow_zero, one_mul, div_self hne]

theorem psiSpecialFun_pos {β x : ℝ} (hx : 0 < x) (hβx : 0 < x + β + 1 / 2) :
    0 < psiSpecialFun β x := by
  rw [psiSpecialFun_def]
  refine div_pos (Real.Gamma_pos_of_pos hβx)
    (mul_pos (rpow_pos_of_pos hx β) (Real.Gamma_pos_of_pos (by linarith)))

/-- The single-step ratio factor
`R_β(x) = (1 + 1/x)^β * (x + 1/2) / (x + β + 1/2)` from the proof of Lemma 10
(`exps-moments.tex:385`). -/
noncomputable def ratioSpecialFun (β x : ℝ) : ℝ :=
  (1 + 1 / x) ^ β * ((x + 1 / 2) / (x + β + 1 / 2))

theorem ratioSpecialFun_def (β x : ℝ) :
    ratioSpecialFun β x = (1 + 1 / x) ^ β * ((x + 1 / 2) / (x + β + 1 / 2)) := by rfl

theorem ratioSpecialFun_pos {β x : ℝ} (hx : 0 < x) (hβx : 0 < x + β + 1 / 2) :
    0 < ratioSpecialFun β x := by
  rw [ratioSpecialFun_def]
  refine mul_pos (rpow_pos_of_pos (by positivity) β) (div_pos (by linarith) hβx)

/-! ### 5. Low-moment functional `M_p` and Section 3 integral-representation kernels -/

/-- The low-moment functional
`M_p(x_1, …, x_n) = 𝔼[(∑_{j=1}^n √(x_j) ℰ_j)^p]` for `p > -1` and `x_1, …, x_n ≥ 0`
(`exps-moments.tex:219`, ). -/
noncomputable def lowMomentMp {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ ω, (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ p ∂iidExpMeasure n

theorem lowMomentMp_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lowMomentMp p x = ∫ ω, (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ p ∂iidExpMeasure n := by rfl

@[simp]
theorem lowMomentMp_zero_exponent {n : ℕ} (x : Fin n → ℝ) :
    lowMomentMp 0 x = 1 := by
  simp [lowMomentMp]

theorem lowMomentMp_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    0 ≤ lowMomentMp p x := by
  rw [lowMomentMp_def]
  have hae : ∀ᵐ ω ∂iidExpMeasure n, 0 ≤ (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ p := by
    filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
    refine rpow_nonneg (Finset.sum_nonneg (fun j _ ↦ ?_)) p
    exact mul_nonneg (Real.sqrt_nonneg (x j)) (le_of_lt (hω j))
  exact integral_nonneg_of_ae hae

/-- The Laplace transform product
`P(x) = 𝔼[exp(-∑_{j=1}^n √(x_j) ℰ_j)] = ∏_{j=1}^n 1 / (1 + √(x_j))`
from the proof of Lemma 14 (`exps-moments.tex:616`). -/
noncomputable def laplaceProdP {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, (1 + Real.sqrt (x j))⁻¹

theorem laplaceProdP_def {n : ℕ} (x : Fin n → ℝ) :
    laplaceProdP x = ∏ j : Fin n, (1 + Real.sqrt (x j))⁻¹ := by rfl

theorem laplaceProdP_pos {n : ℕ} (x : Fin n → ℝ) :
    0 < laplaceProdP x :=
  Finset.prod_pos (fun j _ ↦ inv_pos.mpr (by positivity))

theorem laplaceProdP_le_one {n : ℕ} (x : Fin n → ℝ) :
    laplaceProdP x ≤ 1 := by
  rw [laplaceProdP_def]
  refine Finset.prod_le_one₀ (fun j _ ↦ inv_nonneg.mpr (by positivity)) (fun j _ ↦ ?_)
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg (x j)))

/-- The sign-adjusted exponential Taylor remainder
`Q_k(t) = (-1)^(k+1) (e^(-t) - ∑_{j=0}^k (-1)^j / j! * t^j)` from Lemma 12 (,
`exps-moments.tex:566`). -/
noncomputable def taylorRemainderQk (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) *
    (Real.exp (-t) - ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j)

theorem taylorRemainderQk_def (k : ℕ) (t : ℝ) :
    taylorRemainderQk k t =
      (-1 : ℝ) ^ (k + 1) *
        (Real.exp (-t) - ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j) :=
  by rfl

@[simp]
theorem taylorRemainderQk_zero_right (k : ℕ) :
    taylorRemainderQk k 0 = 0 := by
  rw [taylorRemainderQk_def, neg_zero, Real.exp_zero, Finset.sum_range_succ']
  simp

theorem taylorRemainderQk_zero_left (t : ℝ) :
    taylorRemainderQk 0 t = 1 - Real.exp (-t) := by
  rw [taylorRemainderQk_def, Finset.sum_range_one]
  norm_num

theorem taylorRemainderQk_one (t : ℝ) :
    taylorRemainderQk 1 t = Real.exp (-t) - 1 + t := by
  rw [taylorRemainderQk_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

theorem taylorRemainderQk_two (t : ℝ) :
    taylorRemainderQk 2 t = -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
  rw [taylorRemainderQk_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]
  ring

theorem taylorRemainderQk_three (t : ℝ) :
    taylorRemainderQk 3 t = Real.exp (-t) - 1 + t - t ^ 2 / 2 + t ^ 3 / 6 := by
  rw [taylorRemainderQk_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]
  ring

/-- The normalizing integral constant `C_p = ∫_0^∞ Q_k(t) t^(-p-1) dt` for `k < p < k + 1`
from Lemma 12 (, `exps-moments.tex:570`). -/
noncomputable def integralConstCp (k : ℕ) (p : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), taylorRemainderQk k t * t ^ (-p - 1)

theorem integralConstCp_def (k : ℕ) (p : ℝ) :
    integralConstCp k p = ∫ t in Ioi (0 : ℝ), taylorRemainderQk k t * t ^ (-p - 1) := by rfl

/-- The averaged exponential Taylor remainder
`F_k(x_1, …, x_n) = 𝔼[Q_k(∑_{j=1}^n √(x_j) ℰ_j)]` from Section 3.2 (`exps-moments.tex:587`). -/
noncomputable def expRemainderFk {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∫ ω, taylorRemainderQk k (∑ j : Fin n, Real.sqrt (x j) * ω j) ∂iidExpMeasure n

theorem expRemainderFk_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    expRemainderFk k x =
      ∫ ω, taylorRemainderQk k (∑ j : Fin n, Real.sqrt (x j) * ω j) ∂iidExpMeasure n := by rfl

@[simp]
theorem expRemainderFk_zero_vec {n : ℕ} (k : ℕ) :
    expRemainderFk k (0 : Fin n → ℝ) = 0 := by
  simp [expRemainderFk_def]

/-! ### 6. Formal statements of the paper's open conjectures (Remark 2 and Section 4.2) -/

/-- The balanced alternating unit vector
`x_⋆ = (1/√(2m), -1/√(2m), 1/√(2m), -1/√(2m), …)` on `Fin (2 * m)` from Remark 2
(, `exps-moments.tex:191`). -/
noncomputable def balancedAlternatingVec (m : ℕ) (j : Fin (2 * m)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) / Real.sqrt (2 * m : ℝ)

theorem balancedAlternatingVec_def (m : ℕ) (j : Fin (2 * m)) :
    balancedAlternatingVec m j = (-1 : ℝ) ^ (j : ℕ) / Real.sqrt (2 * m : ℝ) := by rfl

theorem sum_sq_balancedAlternatingVec {m : ℕ} (hm : 0 < m) :
    (∑ j : Fin (2 * m), (balancedAlternatingVec m j) ^ 2) = 1 := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hsq : ∀ j : Fin (2 * m), (balancedAlternatingVec m j) ^ 2 = (2 * (m : ℝ))⁻¹ := by
    intro j
    rw [balancedAlternatingVec_def, div_pow, ← pow_mul, mul_comm (j : ℕ) 2,
      Even.neg_one_pow (even_two_mul (j : ℕ)), Real.sq_sqrt hm_pos.le, one_div]
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel₀ hm_pos.ne']

/-- **Fixed-even-`n` balanced extremizer conjecture** (,
`exps-moments.tex:191`): for every `m ≥ 1` and `p ≥ 2`, the minimum of `‖S_x‖_p` over
all `x ∈ ℝ^(2m)` with `∑ x_j^2 = 1` is attained at `x_⋆ = balancedAlternatingVec m`. -/
def FixedEvenNExtremizerConjecture : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (p : ℝ), 2 ≤ p → ∀ (x : Fin (2 * m) → ℝ),
    (∑ j : Fin (2 * m), (x j) ^ 2) = 1 →
      expLinearCombLpNorm p (balancedAlternatingVec m) ≤ expLinearCombLpNorm p x

/-- **Centred `L_p`–`L_q` Gaussian comparison conjecture** (Section 4.2, `exps-moments.tex:750`):
for every `2 ≤ p ≤ q`, `n ≥ 1`, and `x_1, …, x_n ∈ ℝ` with `∑_{j=1}^n x_j = 0`,
`‖S_x‖_p ≤ (‖G‖_p / ‖G‖_q) ‖S_x‖_q`. -/
def CentredLpLqGaussianConjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (p q : ℝ), 2 ≤ p → p ≤ q → ∀ (x : Fin n → ℝ),
    (∑ j : Fin n, x j) = 0 →
      expLinearCombLpNorm p x ≤
        (stdGaussianLpNorm p / stdGaussianLpNorm q) * expLinearCombLpNorm q x

/-- **Centred moment-ratio log-convexity conjecture** (Section 4.2, `exps-moments.tex:756`):
for every `n ≥ 1` and `x_1, …, x_n ∈ ℝ` with `∑_{j=1}^n x_j = 0`, the function
`p ↦ 𝔼|S_x|^p / 𝔼|G|^p` is log-convex on `(2, +∞)`. -/
def CentredMomentRatioLogConvexConjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → ℝ),
    (∑ j : Fin n, x j) = 0 →
      ConvexOn ℝ (Ioi (2 : ℝ))
        (fun p : ℝ ↦ Real.log (expLinearCombMoment p x / stdGaussianAbsMoment p))

end Papers.arxiv_2602_03058

end
