module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Finite-Sample Expectation, Vector Variance, and Conditional Variance Calculus

Formalizes the finite-sample uniform expectation, vector second moment, vector variance, fiberwise
conditional expectation $\mathbb{E}[\cdot \mid X, F]$, conditional variance
$\mathrm{Var}(\cdot \mid X, F)$, $L^2$-orthogonality of conditional residuals, the law of total
variance, partition-refinement variance monotonicity, and empirical conditional independence on
real inner product spaces used in Section 5.1, Remark 5.3, and Appendix A of `arXiv:2601.21470v1`,
bridged to `ProbabilityTheory.sampleMean`, `ProbabilityTheory.variance`, and
`MeasureTheory.condExp` on the uniform empirical probability measure on `Fin n`.

## Main declarations

* `Papers.arxiv_2601_21470.empScalarMean`, `Papers.arxiv_2601_21470.empMean`,
  `Papers.arxiv_2601_21470.empSecondMoment`, `Papers.arxiv_2601_21470.empVar`:
  uniform empirical scalar mean (backed by `ProbabilityTheory.sampleMean`), vector mean, vector
  second moment, and vector variance.
* `Papers.arxiv_2601_21470.empiricalProbMeasure`,
  `Papers.arxiv_2601_21470.isProbabilityMeasure_empiricalProbMeasure`,
  `Papers.arxiv_2601_21470.integral_empiricalProbMeasure_eq_empMean`,
  `Papers.arxiv_2601_21470.variance_empiricalProbMeasure_eq_empVar`,
  `Papers.arxiv_2601_21470.condExp_empiricalProbMeasure_eq_condExpFin`: measure-theoretic
  empirical probability measure $\frac{1}{n}\sum_{i=1}^n \delta_i$ on `Fin n` and exact bridges
  to Bochner expectation, `ProbabilityTheory.variance`, and `MeasureTheory.condExp`.
* `Papers.arxiv_2601_21470.fiberFin`, `Papers.arxiv_2601_21470.condExpFin`,
  `Papers.arxiv_2601_21470.condVarFin`: fiberwise conditional expectation and conditional
  variance given a conditioning map $\pi : \mathrm{Fin}\,n \to Z$ (modeling $(X^i, F^i)$).
* `Papers.arxiv_2601_21470.empVar_sub_add_eq_of_condExpFin`,
  `Papers.arxiv_2601_21470.empVar_eq_empMean_condVarFin_add_empVar_condExpFin`,
  `Papers.arxiv_2601_21470.empMean_condVarFin_comp_eq`,
  `Papers.arxiv_2601_21470.empMean_condVarFin_le_of_comp`,
  `Papers.arxiv_2601_21470.condExpFin_pair_eq_of_condIndep`,
  `Papers.arxiv_2601_21470.empScalarMean_condVarFin_eq_of_condIndep`: projection-property
  variance decomposition, law of total variance, monotone interpolation between perfect
  predictions ($F = Y$) and uninformative predictions, and conditional independence ($F \perp Y \mid
  X$).

## Source correspondence

From `arXiv:2601.21470`, Section `\label{sec:formulation}`, Section
`\label{sec:theory}`, and Appendix `\label{app:proof_warmup}`:

* `\label{eq:g_moment}`: `Papers.arxiv_2601_21470.condExpFin`,
  `Papers.arxiv_2601_21470.condExp_empiricalProbMeasure_eq_condExpFin`,
  `Papers.arxiv_2601_21470.empMean_condExpFin`.
* `\label{app:proof_warmup}`: `Papers.arxiv_2601_21470.empVar_sub_add_eq_of_condExpFin`,
  `Papers.arxiv_2601_21470.empVar_eq_empMean_condVarFin_add_empVar_condExpFin`.
* `\label{rem:extreme}`: `Papers.arxiv_2601_21470.condVarFin_eq_zero_of_const_on_fibers`,
  `Papers.arxiv_2601_21470.empMean_condVarFin_comp_eq`,
  `Papers.arxiv_2601_21470.empMean_condVarFin_le_of_comp`,
  `Papers.arxiv_2601_21470.condExpFin_pair_eq_of_condIndep`,
  `Papers.arxiv_2601_21470.empScalarMean_condVarFin_eq_of_condIndep`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Scalar empirical mean and conditioning fibers -/

section ScalarMeanAndFibers

/-- Uniform empirical mean $\mathbb{E}_i[f_i] = \frac{1}{n}\sum_{i=1}^n f_i$ of a real-valued
sample family `f : Fin n → ℝ`, backed by `ProbabilityTheory.sampleMean`. -/
abbrev empScalarMean {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean f

/-- Defining formula for `empScalarMean`. -/
theorem empScalarMean_def {n : ℕ} (f : Fin n → ℝ) :
    empScalarMean f = (n : ℝ)⁻¹ * ∑ i : Fin n, f i := by
  change ProbabilityTheory.sampleMean f = (n : ℝ)⁻¹ * ∑ i : Fin n, f i
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

/-- Nonnegativity of `empScalarMean` for a pointwise nonnegative function. -/
theorem empScalarMean_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ empScalarMean f := by
  rw [empScalarMean_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun i _ ↦ hf i)

/-- Monotonicity of `empScalarMean`. -/
theorem empScalarMean_mono {n : ℕ} {f g : Fin n → ℝ} (hfg : ∀ i, f i ≤ g i) :
    empScalarMean f ≤ empScalarMean g := by
  rw [empScalarMean_def, empScalarMean_def]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hfg i) (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Fiber `{j : Fin n | π j = z}` of a conditioning map `π : Fin n → Z`. -/
def fiberFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (z : Z) : Finset (Fin n) :=
  univ.filter fun j ↦ π j = z

/-- Defining formula for `fiberFin`. -/
theorem fiberFin_def {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (z : Z) :
    fiberFin π z = univ.filter fun j ↦ π j = z := by rfl

/-- Membership in `fiberFin π z` is equivalent to `π j = z`. -/
@[simp, grind =]
theorem mem_fiberFin_iff {n : ℕ} {Z : Type*} [DecidableEq Z] {π : Fin n → Z} {z : Z}
    {j : Fin n} : j ∈ fiberFin π z ↔ π j = z := by
  simp [fiberFin]

/-- Every index `i : Fin n` belongs to its own fiber `fiberFin π (π i)`. -/
theorem self_mem_fiberFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (i : Fin n) :
    i ∈ fiberFin π (π i) := by
  simp [fiberFin]

/-- The cardinality of `fiberFin π (π i)` is strictly positive. -/
theorem card_fiberFin_pos {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (i : Fin n) :
    0 < (fiberFin π (π i)).card :=
  card_pos.2 ⟨i, self_mem_fiberFin π i⟩

end ScalarMeanAndFibers

/-! ### Vector empirical mean and fiberwise conditional expectation -/

section VectorMeanAndCondExp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniform empirical mean $\mathbb{E}_i[V_i] = \frac{1}{n}\sum_{i=1}^n V_i$ of a vector-valued
sample family `V : Fin n → E`. -/
def empMean {n : ℕ} (V : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, V i

/-- Defining formula for `empMean`. -/
theorem empMean_def {n : ℕ} (V : Fin n → E) :
    empMean V = (n : ℝ)⁻¹ • ∑ i : Fin n, V i := by rfl

/-- On scalar functions `Fin n → ℝ`, `empMean` agrees with `empScalarMean`. -/
theorem empMean_eq_empScalarMean {n : ℕ} (f : Fin n → ℝ) :
    empMean f = empScalarMean f := by
  rw [empMean_def, empScalarMean_def, smul_eq_mul]

/-- Linearity of `empMean` over vector addition. -/
@[simp]
theorem empMean_add {n : ℕ} (U V : Fin n → E) :
    empMean (fun i ↦ U i + V i) = empMean U + empMean V := by
  simp [empMean, sum_add_distrib, smul_add]

/-- Linearity of `empMean` over vector subtraction. -/
@[simp]
theorem empMean_sub {n : ℕ} (U V : Fin n → E) :
    empMean (fun i ↦ U i - V i) = empMean U - empMean V := by
  simp [empMean, sum_sub_distrib, smul_sub]

/-- The sum of centered deviations `V i - empMean V` over `i : Fin n` is zero for `0 < n`. -/
theorem sum_sub_empMean_eq_zero {n : ℕ} (hn : 0 < n) (V : Fin n → E) :
    ∑ i : Fin n, (V i - empMean V) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, empMean,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]

/-- Conditional expectation
$\mathbb{E}[V \mid \pi](i) = \frac{1}{|S_\pi(i)|}\sum_{j \in S_\pi(i)} V_j$ given a conditioning
map `π : Fin n → Z` (modeling $(X^i, F^i)$). -/
def condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    (i : Fin n) : E :=
  ((fiberFin π (π i)).card : ℝ)⁻¹ • ∑ j ∈ fiberFin π (π i), V j

/-- Defining formula for `condExpFin`. -/
theorem condExpFin_def {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    (i : Fin n) :
    condExpFin π V i = ((fiberFin π (π i)).card : ℝ)⁻¹ • ∑ j ∈ fiberFin π (π i), V j := by rfl

/-- `condExpFin π V` is constant on the fibers of `π`. -/
theorem condExpFin_eq_of_eq {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    {i j : Fin n} (hij : π i = π j) :
    condExpFin π V i = condExpFin π V j := by
  simp [condExpFin, hij]

/-- Linearity of `condExpFin` over vector addition. -/
@[simp]
theorem condExpFin_add {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (U V : Fin n → E)
    (i : Fin n) :
    condExpFin π (fun j ↦ U j + V j) i = condExpFin π U i + condExpFin π V i := by
  simp [condExpFin, sum_add_distrib, smul_add]

/-- Linearity of `condExpFin` over vector subtraction. -/
@[simp]
theorem condExpFin_sub {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (U V : Fin n → E)
    (i : Fin n) :
    condExpFin π (fun j ↦ U j - V j) i = condExpFin π U i - condExpFin π V i := by
  simp [condExpFin, sum_sub_distrib, smul_sub]

/-- On every fiber `fiberFin π z`, the sum of `condExpFin π V` equals the sum of `V`. -/
theorem sum_fiberFin_condExpFin_eq {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (V : Fin n → E) (z : Z) :
    ∑ i ∈ fiberFin π z, condExpFin π V i = ∑ i ∈ fiberFin π z, V i := by
  rcases (fiberFin π z).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hcard : ((fiberFin π z).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
    have hconst : ∀ i ∈ fiberFin π z,
        condExpFin π V i = ((fiberFin π z).card : ℝ)⁻¹ • ∑ j ∈ fiberFin π z, V j := by
      intro i hi
      rw [mem_fiberFin_iff] at hi
      simp [condExpFin, hi]
    rw [sum_congr rfl hconst, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard, one_smul]

/-- Law of total expectation (tower property):
$\mathbb{E}[\mathbb{E}[V \mid \pi]] = \mathbb{E}[V]$. -/
@[simp, grind =]
theorem empMean_condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E) :
    empMean (condExpFin π V) = empMean V := by
  simp only [empMean]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ mem_image_of_mem π (mem_univ _))]
  symm
  rw [← sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ mem_image_of_mem π (mem_univ _))]
  exact sum_congr rfl fun z _ ↦ (sum_fiberFin_condExpFin_eq π V z).symm

/-- The conditional residual $V - \mathbb{E}[V \mid \pi]$ has zero empirical mean. -/
theorem empMean_sub_condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (V : Fin n → E) :
    empMean (fun i ↦ V i - condExpFin π V i) = 0 := by
  rw [empMean_sub, empMean_condExpFin, sub_self]

/-- When `V` is constant on the fibers of `π` (e.g., perfect predictions $F = Y$ where $(X, F)$
determines $Y$ and hence $\nabla_\theta \ell_{\theta_\star}(X, Y)$), the conditional expectation
equals `V`. -/
theorem condExpFin_eq_self_of_const_on_fibers {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V : Fin n → E) (hV : ∀ i j : Fin n, π i = π j → V i = V j) (i : Fin n) :
    condExpFin π V i = V i := by
  have hcard : ((fiberFin π (π i)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_fiberFin_pos π i).ne'
  have hconst : ∀ j ∈ fiberFin π (π i), V j = V i :=
    fun j hj ↦ hV j i (mem_fiberFin_iff.1 hj)
  rw [condExpFin, sum_congr rfl hconst, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

end VectorMeanAndCondExp

/-! ### Empirical second moments, vector variance, and conditional variance -/

section NormedMoments

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform empirical second moment
$\mathbb{E}_i[\|V_i\|_2^2] = \frac{1}{n}\sum_{i=1}^n \|V_i\|_2^2$. -/
def empSecondMoment {n : ℕ} (V : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖V i‖ ^ 2

/-- Defining formula for `empSecondMoment`. -/
theorem empSecondMoment_def {n : ℕ} (V : Fin n → E) :
    empSecondMoment V = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖V i‖ ^ 2 := by rfl

/-- Empirical second moment is nonnegative. -/
theorem empSecondMoment_nonneg {n : ℕ} (V : Fin n → E) : 0 ≤ empSecondMoment V :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

end NormedMoments

section NormedSpaceVariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform empirical vector variance
$\mathrm{Var}_i(V_i) = \frac{1}{n}\sum_{i=1}^n \|V_i - \mathbb{E}_j[V_j]\|_2^2$. -/
def empVar {n : ℕ} (V : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖V i - empMean V‖ ^ 2

/-- Defining formula for `empVar`. -/
theorem empVar_def {n : ℕ} (V : Fin n → E) :
    empVar V = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖V i - empMean V‖ ^ 2 := by rfl

/-- Empirical vector variance is nonnegative. -/
theorem empVar_nonneg {n : ℕ} (V : Fin n → E) : 0 ≤ empVar V :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance is invariant under negation: $\mathrm{Var}(-V) = \mathrm{Var}(V)$. -/
@[simp]
theorem empVar_neg {n : ℕ} (V : Fin n → E) :
    empVar (fun i ↦ -V i) = empVar V := by
  have hmean : empMean (fun i ↦ -V i) = -empMean V := by
    simp [empMean, sum_neg_distrib]
  simp only [empVar, hmean]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← neg_add', norm_neg, sub_eq_add_neg]

/-- Variance of a difference is symmetric:
$\mathrm{Var}(U - V) = \mathrm{Var}(V - U)$. -/
theorem empVar_sub_comm {n : ℕ} (U V : Fin n → E) :
    empVar (fun i ↦ U i - V i) = empVar (fun i ↦ V i - U i) := by
  have h : (fun i ↦ U i - V i) = (fun i ↦ -(V i - U i)) := by ext i; abel
  rw [h, empVar_neg]

/-- Conditional variance
$\mathrm{Var}(V \mid \pi)(i) =
\frac{1}{|S_\pi(i)|}\sum_{j \in S_\pi(i)} \|V_j - \mathbb{E}[V \mid \pi](i)\|_2^2$
given `π : Fin n → Z`. -/
def condVarFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    (i : Fin n) : ℝ :=
  ((fiberFin π (π i)).card : ℝ)⁻¹ * ∑ j ∈ fiberFin π (π i), ‖V j - condExpFin π V i‖ ^ 2

/-- Defining formula for `condVarFin`. -/
theorem condVarFin_def {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    (i : Fin n) :
    condVarFin π V i =
      ((fiberFin π (π i)).card : ℝ)⁻¹ *
        ∑ j ∈ fiberFin π (π i), ‖V j - condExpFin π V i‖ ^ 2 := by rfl

/-- Pointwise nonnegativity of `condVarFin`. -/
theorem condVarFin_nonneg {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z) (V : Fin n → E)
    (i : Fin n) : 0 ≤ condVarFin π V i :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The variance of the conditional residual $V - \mathbb{E}[V \mid \pi]$ equals its second moment
and equals the expected conditional variance $\mathbb{E}[\mathrm{Var}(V \mid \pi)]$. -/
theorem empVar_sub_condExpFin_eq_empScalarMean_condVarFin {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V : Fin n → E) :
    empVar (fun i ↦ V i - condExpFin π V i) = empScalarMean (condVarFin π V) := by
  simp only [empVar, empMean_sub_condExpFin, sub_zero, empScalarMean_def]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ mem_image_of_mem π (mem_univ _))]
  symm
  rw [← sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ mem_image_of_mem π (mem_univ _))]
  refine sum_congr rfl fun z hz ↦ ?_
  rcases mem_image.1 hz with ⟨i₀, _, rfl⟩
  have hcard : ((fiberFin π (π i₀)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_fiberFin_pos π i₀).ne'
  have hconst : ∀ i ∈ fiberFin π (π i₀), condVarFin π V i = condVarFin π V i₀ := by
    intro i hi
    have hpi : π i = π i₀ := mem_fiberFin_iff.1 hi
    simp [condVarFin, hpi, condExpFin_eq_of_eq π V hpi]
  change ∑ i ∈ fiberFin π (π i₀), condVarFin π V i =
    ∑ i ∈ fiberFin π (π i₀), ‖V i - condExpFin π V i‖ ^ 2
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, condVarFin, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hpi : π j = π i₀ := mem_fiberFin_iff.1 hj
  rw [condExpFin_eq_of_eq π V hpi]

/-- Under perfect predictions (`V` constant on fibers of `π`), `condVarFin π V i = 0`. -/
theorem condVarFin_eq_zero_of_const_on_fibers {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V : Fin n → E) (hV : ∀ i j : Fin n, π i = π j → V i = V j) (i : Fin n) :
    condVarFin π V i = 0 := by
  rw [condVarFin]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj ↦ ?_)
  have hpi : π j = π i := mem_fiberFin_iff.1 hj
  rw [condExpFin_eq_self_of_const_on_fibers π V hV i, hV j i hpi, sub_self, norm_zero, sq, mul_zero]

/-- Under perfect predictions (`V` constant on fibers of `π`), the expected conditional variance
vanishes: $\mathbb{E}[\mathrm{Var}(V \mid \pi)] = 0$. -/
theorem empScalarMean_condVarFin_eq_zero_of_const_on_fibers {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V : Fin n → E) (hV : ∀ i j : Fin n, π i = π j → V i = V j) :
    empScalarMean (condVarFin π V) = 0 := by
  simp [empScalarMean, condVarFin_eq_zero_of_const_on_fibers π V hV]

end NormedSpaceVariance

/-! ### Inner-product orthogonality, total variance, and refinement monotonicity -/

section InnerProductVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallelogram inequality $\|a + b\|_2^2 \le 2\|a\|_2^2 + 2\|b\|_2^2$ on a real inner product
space. -/
theorem norm_add_sq_le_two_mul_norm_sq (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  have h3 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg ‖a - b‖
  linarith

/-- Variance subadditivity $\mathrm{Var}(U + V) \le 2\mathrm{Var}(U) + 2\mathrm{Var}(V)$. -/
theorem empVar_add_le_two_mul {n : ℕ} (U V : Fin n → E) :
    empVar (fun i ↦ U i + V i) ≤ 2 * empVar U + 2 * empVar V := by
  have hpt : ∀ i : Fin n,
      ‖U i + V i - empMean (fun j ↦ U j + V j)‖ ^ 2 ≤
        2 * ‖U i - empMean U‖ ^ 2 + 2 * ‖V i - empMean V‖ ^ 2 := by
    intro i
    have hsplit : U i + V i - empMean (fun j ↦ U j + V j) =
        (U i - empMean U) + (V i - empMean V) := by
      rw [empMean_add]
      abel
    rw [hsplit]
    exact norm_add_sq_le_two_mul_norm_sq _ _
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ ↦ hpt i)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [empVar, sum_add_distrib, ← mul_sum] at hsum ⊢
  linarith

/-- Bias-variance decomposition for any reference vector `c : E`:
$\frac{1}{n}\sum_{i=1}^n \|V_i - c\|_2^2 = \mathrm{Var}(V) + \|\mathbb{E}[V] - c\|_2^2$. -/
theorem empSecondMoment_sub_const_eq {n : ℕ} (hn : 0 < n) (V : Fin n → E) (c : E) :
    empSecondMoment (fun i ↦ V i - c) = empVar V + ‖empMean V - c‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum : ∑ i : Fin n, ‖V i - c‖ ^ 2 =
      (∑ i : Fin n, ‖V i - empMean V‖ ^ 2) + (n : ℝ) * ‖empMean V - c‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖V i - c‖ ^ 2 =
        ‖V i - empMean V‖ ^ 2 + 2 * ⟪V i - empMean V, empMean V - c⟫ + ‖empMean V - c‖ ^ 2 := by
      intro i
      have hsplit : V i - c = (V i - empMean V) + (empMean V - c) := by abel
      rw [hsplit, norm_add_sq_real]
    simp_rw [hpt, sum_add_distrib, ← mul_sum, ← sum_inner, sum_sub_empMean_eq_zero hn,
      inner_zero_left, mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empSecondMoment, hsum, mul_add, ← empVar, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- When `c = -empMean V` (so `empMean V + c = 0`), the second moment of `V i + c` equals the
variance of `V`. -/
theorem empSecondMoment_add_eq_empVar_of_empMean_eq_neg {n : ℕ} (hn : 0 < n) (V : Fin n → E)
    {c : E} (hc : empMean V = -c) :
    empSecondMoment (fun i ↦ V i + c) = empVar V := by
  have hsub : (fun i ↦ V i + c) = (fun i ↦ V i - (-c)) := by ext i; abel
  rw [hsub, empSecondMoment_sub_const_eq hn, hc, sub_self, norm_zero, sq, mul_zero, add_zero]

/-- Standard variance decomposition
$\mathrm{Var}(V) = \mathbb{E}[\|V\|_2^2] - \|\mathbb{E}[V]\|_2^2$. -/
theorem empSecondMoment_eq_empVar_add_norm_empMean_sq {n : ℕ} (hn : 0 < n) (V : Fin n → E) :
    empSecondMoment V = empVar V + ‖empMean V‖ ^ 2 := by
  simpa using empSecondMoment_sub_const_eq hn V 0

/-- Vector variance is bounded above by the second moment:
$\mathrm{Var}(V) \le \mathbb{E}[\|V\|_2^2]$. -/
theorem empVar_le_empSecondMoment {n : ℕ} (V : Fin n → E) :
    empVar V ≤ empSecondMoment V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empVar, empSecondMoment]
  · rw [empSecondMoment_eq_empVar_add_norm_empMean_sq hn]
    linarith [sq_nonneg ‖empMean V‖]

/-- For any function `W : Fin n → E` that is constant on the fibers of `π`, the sum of
`⟪V i - condExpFin π V i, W i⟫` over `Fin n` vanishes. -/
theorem sum_inner_sub_condExpFin_eq_zero {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (V W : Fin n → E) (hW : ∀ i j : Fin n, π i = π j → W i = W j) :
    ∑ i : Fin n, ⟪V i - condExpFin π V i, W i⟫ = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ mem_image_of_mem π (mem_univ _))]
  refine sum_eq_zero fun z hz ↦ ?_
  rcases mem_image.1 hz with ⟨i₀, _, rfl⟩
  have hW_const : ∀ i ∈ fiberFin π (π i₀), W i = W i₀ := by
    intro i hi
    exact hW i i₀ (mem_fiberFin_iff.1 hi)
  have hrew : ∑ i ∈ fiberFin π (π i₀), ⟪V i - condExpFin π V i, W i⟫ =
      ∑ i ∈ fiberFin π (π i₀), ⟪V i - condExpFin π V i, W i₀⟫ :=
    sum_congr rfl fun i hi ↦ by rw [hW_const i hi]
  change ∑ i ∈ fiberFin π (π i₀), ⟪V i - condExpFin π V i, W i⟫ = 0
  rw [hrew, ← sum_inner, sum_sub_distrib, sum_fiberFin_condExpFin_eq, sub_self, inner_zero_left]

/-- Pythagorean second-moment decomposition for any `π`-measurable vector family `W`:
$\mathbb{E}[\|V - \mathbb{E}[V \mid \pi] + W\|_2^2] =
\mathbb{E}[\mathrm{Var}(V \mid \pi)] + \mathbb{E}[\|W\|_2^2]$. -/
theorem empSecondMoment_sub_condExpFin_add_eq {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V W : Fin n → E) (hW : ∀ i j : Fin n, π i = π j → W i = W j) :
    empSecondMoment (fun i ↦ V i - condExpFin π V i + W i) =
      empScalarMean (condVarFin π V) + empSecondMoment W := by
  have hsum : ∑ i : Fin n, ‖V i - condExpFin π V i + W i‖ ^ 2 =
      (∑ i : Fin n, ‖V i - condExpFin π V i‖ ^ 2) + ∑ i : Fin n, ‖W i‖ ^ 2 := by
    simp_rw [norm_add_sq_real, sum_add_distrib, ← mul_sum,
      sum_inner_sub_condExpFin_eq_zero π V W hW, mul_zero, add_zero]
  have hvar := empVar_sub_condExpFin_eq_empScalarMean_condVarFin π V
  simp only [empVar, empMean_sub_condExpFin, sub_zero] at hvar
  rw [empSecondMoment, hsum, mul_add, hvar, ← empSecondMoment]

/-- Orthogonal variance decomposition for any `π`-measurable vector family `W`:
$\mathrm{Var}(V - \mathbb{E}[V \mid \pi] + W) =
\mathrm{Var}(V - \mathbb{E}[V \mid \pi]) + \mathrm{Var}(W)$. -/
theorem empVar_sub_condExpFin_add_eq {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (V W : Fin n → E) (hW : ∀ i j : Fin n, π i = π j → W i = W j) :
    empVar (fun i ↦ V i - condExpFin π V i + W i) =
      empVar (fun i ↦ V i - condExpFin π V i) + empVar W := by
  have hmean : empMean (fun i ↦ V i - condExpFin π V i + W i) = empMean W := by
    rw [empMean_add, empMean_sub_condExpFin, zero_add]
  have hW_sub : ∀ i j : Fin n, π i = π j → W i - empMean W = W j - empMean W := by
    intro i j hij
    rw [hW i j hij]
  have hpt : (fun i ↦ V i - condExpFin π V i + W i -
      empMean (fun j ↦ V j - condExpFin π V j + W j)) =
      (fun i ↦ V i - condExpFin π V i + (W i - empMean W)) := by
    ext i
    rw [hmean, add_sub_assoc]
  change empSecondMoment (fun i ↦ V i - condExpFin π V i + W i -
    empMean (fun j ↦ V j - condExpFin π V j + W j)) = _
  rw [hpt, empSecondMoment_sub_condExpFin_add_eq π V (fun i ↦ W i - empMean W) hW_sub,
    ← empVar_sub_condExpFin_eq_empScalarMean_condVarFin]
  rfl

/-- Projection-property variance decomposition from Appendix A: when
$\nabla g_\theta = \mathbb{E}[\nabla \ell_\theta \mid \pi]$,
$\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla g_{\tilde\theta_s}) =
\mathrm{Var}(\nabla \ell_{\theta_\star} - \nabla g_{\theta_\star}) +
\mathrm{Var}(\nabla g_{\theta_\star} - \nabla g_{\tilde\theta_s})$. -/
theorem empVar_sub_add_eq_of_condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (UStar USnap : Fin n → E) :
    empVar (fun i ↦ UStar i - condExpFin π USnap i) =
      empVar (fun i ↦ UStar i - condExpFin π UStar i) +
        empVar (fun i ↦ condExpFin π UStar i - condExpFin π USnap i) := by
  have hrew : (fun i ↦ UStar i - condExpFin π USnap i) =
      (fun i ↦ UStar i - condExpFin π UStar i +
        (condExpFin π UStar i - condExpFin π USnap i)) := by
    ext i; abel
  rw [hrew]
  refine empVar_sub_condExpFin_add_eq π UStar
    (fun i ↦ condExpFin π UStar i - condExpFin π USnap i) fun i j hij ↦ ?_
  rw [condExpFin_eq_of_eq π UStar hij, condExpFin_eq_of_eq π USnap hij]

/-- Law of total variance for vector-valued random variables:
$\mathrm{Var}(V) = \mathbb{E}[\mathrm{Var}(V \mid \pi)] +
\mathrm{Var}(\mathbb{E}[V \mid \pi])$. -/
theorem empVar_eq_empMean_condVarFin_add_empVar_condExpFin {n : ℕ} {Z : Type*} [DecidableEq Z]
    (π : Fin n → Z) (V : Fin n → E) :
    empVar V = empScalarMean (condVarFin π V) + empVar (condExpFin π V) := by
  have hrew : V = (fun i ↦ V i - condExpFin π V i + condExpFin π V i) := by
    ext i; abel
  conv_lhs => rw [hrew]
  rw [empVar_sub_condExpFin_add_eq π V (condExpFin π V) (fun _ _ hij ↦ condExpFin_eq_of_eq π V hij),
    empVar_sub_condExpFin_eq_empScalarMean_condVarFin]

/-- Corollary of the law of total variance:
$\mathrm{Var}(\mathbb{E}[V \mid \pi]) \le \mathrm{Var}(V)$. -/
theorem empVar_condExpFin_le_empVar {n : ℕ} {Z : Type*} [DecidableEq Z] (π : Fin n → Z)
    (V : Fin n → E) :
    empVar (condExpFin π V) ≤ empVar V := by
  rw [empVar_eq_empMean_condVarFin_add_empVar_condExpFin π V]
  linarith [empScalarMean_nonneg (condVarFin_nonneg π V)]

/-- Law of total conditional variance under partition refinement (`π₂ = h ∘ π₁`, e.g. conditioning
on $X$ versus $(X, F)$):
$\mathbb{E}[\mathrm{Var}(V \mid h \circ \pi_1)] =
\mathbb{E}[\mathrm{Var}(V \mid \pi_1)] +
\mathbb{E}[\|\mathbb{E}[V \mid \pi_1] - \mathbb{E}[V \mid h \circ \pi_1]\|_2^2]$. -/
theorem empMean_condVarFin_comp_eq {n : ℕ} {Z₁ Z₂ : Type*} [DecidableEq Z₁] [DecidableEq Z₂]
    (π₁ : Fin n → Z₁) (h : Z₁ → Z₂) (V : Fin n → E) :
    empScalarMean (condVarFin (h ∘ π₁) V) =
      empScalarMean (condVarFin π₁ V) +
        empSecondMoment (fun i ↦ condExpFin π₁ V i - condExpFin (h ∘ π₁) V i) := by
  have hrew : (fun i ↦ V i - condExpFin (h ∘ π₁) V i) =
      (fun i ↦ V i - condExpFin π₁ V i + (condExpFin π₁ V i - condExpFin (h ∘ π₁) V i)) := by
    ext i; abel
  have hW : ∀ i j : Fin n, π₁ i = π₁ j →
      condExpFin π₁ V i - condExpFin (h ∘ π₁) V i =
        condExpFin π₁ V j - condExpFin (h ∘ π₁) V j := by
    intro i j hij
    have hcomp : (h ∘ π₁) i = (h ∘ π₁) j := congrArg h hij
    rw [condExpFin_eq_of_eq π₁ V hij, condExpFin_eq_of_eq (h ∘ π₁) V hcomp]
  have hvar := empVar_sub_condExpFin_eq_empScalarMean_condVarFin (h ∘ π₁) V
  simp only [empVar, empMean_sub_condExpFin, sub_zero] at hvar
  rw [← hvar]
  change empSecondMoment (fun i ↦ V i - condExpFin (h ∘ π₁) V i) = _
  rw [hrew, empSecondMoment_sub_condExpFin_add_eq π₁ V _ hW]

/-- Monotone variance reduction from observing predictions $F$ alongside features $X$:
$0 \le \mathbb{E}[\mathrm{Var}(V \mid X, F)] \le
\mathbb{E}[\mathrm{Var}(V \mid X)] \le \mathrm{Var}(V)$. -/
theorem empMean_condVarFin_le_of_comp {n : ℕ} {Z₁ Z₂ : Type*} [DecidableEq Z₁] [DecidableEq Z₂]
    (π₁ : Fin n → Z₁) (h : Z₁ → Z₂) (V : Fin n → E) :
    empScalarMean (condVarFin π₁ V) ≤ empScalarMean (condVarFin (h ∘ π₁) V) := by
  rw [empMean_condVarFin_comp_eq π₁ h V]
  linarith [empSecondMoment_nonneg (fun i ↦ condExpFin π₁ V i - condExpFin (h ∘ π₁) V i)]

/-- When predictions $F$ are conditionally uninformative given $X$
($\mathbb{E}[V \mid X, F] = \mathbb{E}[V \mid X]$), the expected conditional variance given
$(X, F)$ equals the expected conditional variance given $X$. -/
theorem empMean_condVarFin_eq_of_uninformative {n : ℕ} {Z₁ Z₂ : Type*}
    [DecidableEq Z₁] [DecidableEq Z₂] (π₁ : Fin n → Z₁) (h : Z₁ → Z₂) (V : Fin n → E)
    (huninf : ∀ i : Fin n, condExpFin π₁ V i = condExpFin (h ∘ π₁) V i) :
    empScalarMean (condVarFin π₁ V) = empScalarMean (condVarFin (h ∘ π₁) V) := by
  rw [empMean_condVarFin_comp_eq π₁ h V]
  simp [empSecondMoment, huninf]

end InnerProductVariance

/-! ### Measure-theoretic probability bridges -/

section CanonicalMeasureBridges

/-- Uniform empirical probability measure $\frac{1}{n}\sum_{i=1}^n \delta_i$ on `Fin n`, defined
as `(n : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count`. -/
def empiricalProbMeasure (n : ℕ) : MeasureTheory.Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count

/-- Defining formula for `empiricalProbMeasure`. -/
theorem empiricalProbMeasure_def (n : ℕ) :
    empiricalProbMeasure n = (n : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count := by rfl

/-- For `0 < n`, `empiricalProbMeasure n` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_empiricalProbMeasure {n : ℕ} (hn : 0 < n) :
    MeasureTheory.IsProbabilityMeasure (empiricalProbMeasure n) := by
  refine ⟨?_⟩
  rw [empiricalProbMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)

/-- Bochner expectation with respect to `empiricalProbMeasure n` equals `empMean`. -/
theorem integral_empiricalProbMeasure_eq_empMean {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (V : Fin n → E) :
    ∫ i, V i ∂empiricalProbMeasure n = empMean V := by
  rw [empiricalProbMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, empMean_def]

/-- Probability-theoretic variance with respect to `empiricalProbMeasure n` equals `empVar`. -/
theorem variance_empiricalProbMeasure_eq_empVar {n : ℕ} (f : Fin n → ℝ) :
    Var[f; empiricalProbMeasure n] = empVar f := by
  rw [ProbabilityTheory.variance_eq_integral AEMeasurable.of_discrete,
    integral_empiricalProbMeasure_eq_empMean, integral_empiricalProbMeasure_eq_empMean, empVar_def]
  refine congrArg (fun m ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, m i) (funext fun i ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]

private lemma empiricalProbMeasure_real_finset {n : ℕ} (s : Finset (Fin n)) :
    (empiricalProbMeasure n).real (s : Set (Fin n)) = (n : ℝ)⁻¹ * (s.card : ℝ) := by
  rw [measureReal_def, empiricalProbMeasure_def, smul_apply, Measure.count_apply_finset,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private lemma stronglyMeasurable_comap_top {α β Z : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [Finite α] (π : α → Z) (f : Z → β) :
    StronglyMeasurable[MeasurableSpace.comap π ⊤] (f ∘ π) := by
  borelize β
  refine (stronglyMeasurable_iff_measurable_separable (m := MeasurableSpace.comap π ⊤)).2
    ⟨fun s _ ↦ ⟨f ⁻¹' s, trivial, rfl⟩, (Set.finite_range (f ∘ π)).isSeparable⟩

/-- Bridge between measure-theoretic conditional expectation `MeasureTheory.condExp` under
`empiricalProbMeasure n` given `MeasurableSpace.comap π ⊤` and the fiberwise conditional
expectation `condExpFin π V`. -/
theorem condExp_empiricalProbMeasure_eq_condExpFin {n : ℕ} {Z E : Type*} [DecidableEq Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hn : 0 < n) (π : Fin n → Z) (V : Fin n → E) (i : Fin n) :
    ((empiricalProbMeasure n)[V | MeasurableSpace.comap π ⊤]) i = condExpFin π V i := by
  have hprob : IsProbabilityMeasure (empiricalProbMeasure n) :=
    isProbabilityMeasure_empiricalProbMeasure hn
  have hm : MeasurableSpace.comap π ⊤ ≤ (inferInstance : MeasurableSpace (Fin n)) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hcond_meas : StronglyMeasurable[MeasurableSpace.comap π ⊤] (condExpFin π V) := by
    have hcomp : condExpFin π V =
        (fun z : Z ↦ ((fiberFin π z).card : ℝ)⁻¹ • ∑ j ∈ fiberFin π z, V j) ∘ π := by
      ext j; rfl
    rw [hcomp]
    exact stronglyMeasurable_comap_top π
      (fun z ↦ ((fiberFin π z).card : ℝ)⁻¹ • ∑ j ∈ fiberFin π z, V j)
  have hae : condExpFin π V =ᵐ[empiricalProbMeasure n]
      (empiricalProbMeasure n)[V | MeasurableSpace.comap π ⊤] := by
    classical
    refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
      (fun s _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      hcond_meas.aestronglyMeasurable
    rcases hs with ⟨t, _, rfl⟩
    let sf : Finset (Fin n) := Finset.univ.filter fun j ↦ π j ∈ t
    have hsf_coe : (sf : Set (Fin n)) = π ⁻¹' t := by ext j; simp [sf]
    rw [← hsf_coe, setIntegral_finset sf Integrable.of_finite.integrableOn,
      setIntegral_finset sf Integrable.of_finite.integrableOn]
    simp_rw [← Finset.coe_singleton, empiricalProbMeasure_real_finset, Finset.card_singleton,
      Nat.cast_one, mul_one, ← smul_sum]
    congr 1
    have hmaps : (sf : Set (Fin n)).MapsTo π (sf.image π) := fun j hj ↦ mem_image_of_mem π hj
    rw [← sum_fiberwise_of_maps_to hmaps]
    symm
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun z hz ↦ ?_
    rcases mem_image.1 hz with ⟨j₀, hj₀, rfl⟩
    have hzt : π j₀ ∈ t := (mem_filter.1 hj₀).2
    have hfil : sf.filter (fun j ↦ π j = π j₀) = fiberFin π (π j₀) := by
      ext j
      simp only [mem_filter, Finset.mem_univ, true_and, mem_fiberFin_iff, sf]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hzt, h⟩⟩
    rw [hfil, sum_fiberFin_condExpFin_eq]
  have hi_ne : (empiricalProbMeasure n) {i} ≠ 0 := by
    rw [empiricalProbMeasure_def, smul_apply,
      @Measure.count_singleton (Fin n) (inferInstance : MeasurableSpace (Fin n)) _ i,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  by_contra hne
  exact hi_ne (measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 hae.symm))

end CanonicalMeasureBridges

/-! ### Empirical conditional independence ($F \perp Y \mid X$, Remark 5.3) -/

section ConditionalIndependence

private lemma sum_fiberFin_prod_apply {n : ℕ} {E A B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq A] [DecidableEq B]
    (πA : Fin n → A) (πB : Fin n → B) (a : A) (g : B → E) :
    ∑ j ∈ fiberFin πA a, g (πB j) =
      ∑ b ∈ (Finset.univ : Finset (Fin n)).image πB,
        ((fiberFin (fun j ↦ (πA j, πB j)) (a, b)).card : ℝ) • g b := by
  rw [← sum_fiberwise_of_maps_to (g := πB) (fun j _ ↦ mem_image_of_mem πB (Finset.mem_univ j))]
  refine sum_congr rfl fun b _ ↦ ?_
  have hfil : (fiberFin πA a).filter (fun j ↦ πB j = b) =
      fiberFin (fun j ↦ (πA j, πB j)) (a, b) := by
    ext j; simp only [mem_filter, mem_fiberFin_iff, Prod.mk.injEq]
  have hconst : ∀ j ∈ fiberFin (fun j ↦ (πA j, πB j)) (a, b), g (πB j) = g b := fun j hj ↦
    congrArg g (congrArg Prod.snd (mem_fiberFin_iff.1 hj))
  rw [hfil, sum_congr rfl hconst, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Empirical conditional independence ($F \perp Y \mid X$, Remark 5.3):
when for every `(x, f, y)` the joint empirical fiber count satisfies
$|S_{X,F,Y}(x,f,y)| \cdot |S_X(x)| = |S_{X,F}(x,f)| \cdot |S_{X,Y}(x,y)|$, conditioning
$\varphi(X, Y)$ on $(X, F)$ yields the exact same conditional expectation as conditioning on $X$
alone. -/
theorem condExpFin_pair_eq_of_condIndep {n : ℕ} {E 𝓧 𝓕 𝓨 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq 𝓧] [DecidableEq 𝓕] [DecidableEq 𝓨]
    (πX : Fin n → 𝓧) (πF : Fin n → 𝓕) (Y : Fin n → 𝓨) (φ : 𝓧 → 𝓨 → E)
    (hindep : ∀ (x : 𝓧) (f : 𝓕) (y : 𝓨),
      ((fiberFin (fun i ↦ (πX i, πF i, Y i)) (x, f, y)).card : ℝ) * (fiberFin πX x).card =
        (fiberFin (fun i ↦ (πX i, πF i)) (x, f)).card *
          (fiberFin (fun i ↦ (πX i, Y i)) (x, y)).card) :
    ∀ i : Fin n,
      condExpFin (fun j ↦ (πX j, πF j)) (fun j ↦ φ (πX j) (Y j)) i =
        condExpFin πX (fun j ↦ φ (πX j) (Y j)) i := by
  intro i
  set x : 𝓧 := πX i; set f : 𝓕 := πF i
  let πXF : Fin n → 𝓧 × 𝓕 := fun j ↦ (πX j, πF j)
  let πXY : Fin n → 𝓧 × 𝓨 := fun j ↦ (πX j, Y j)
  have hcx : ((fiberFin πX x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_fiberFin_pos πX i).ne'
  have hcxf : ((fiberFin πXF (x, f)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_fiberFin_pos πXF i).ne'
  have hsum_xf : ∑ j ∈ fiberFin πXF (x, f), φ (πX j) (Y j) =
      ∑ y ∈ (Finset.univ : Finset (Fin n)).image Y,
        ((fiberFin (fun j ↦ (πX j, πF j, Y j)) (x, f, y)).card : ℝ) • φ x y := by
    rw [sum_congr rfl (fun j hj ↦ congrArg (fun x' ↦ φ x' (Y j))
        (congrArg Prod.fst (mem_fiberFin_iff.1 hj))),
      sum_fiberFin_prod_apply πXF Y (x, f) (φ x)]
    refine sum_congr rfl fun y _ ↦ ?_
    have hfil : fiberFin (fun j ↦ (πXF j, Y j)) ((x, f), y) =
        fiberFin (fun j ↦ (πX j, πF j, Y j)) (x, f, y) := by
      ext j; simp only [mem_fiberFin_iff, πXF, Prod.mk.injEq, and_assoc]
    rw [hfil]
  have hsum_x : ∑ j ∈ fiberFin πX x, φ (πX j) (Y j) =
      ∑ y ∈ (Finset.univ : Finset (Fin n)).image Y,
        ((fiberFin πXY (x, y)).card : ℝ) • φ x y := by
    rw [sum_congr rfl (fun j hj ↦ by rw [mem_fiberFin_iff.1 hj]),
      sum_fiberFin_prod_apply πX Y x (φ x)]
  rw [condExpFin_def, condExpFin_def]
  change ((fiberFin πXF (x, f)).card : ℝ)⁻¹ • ∑ j ∈ fiberFin πXF (x, f), φ (πX j) (Y j) =
    ((fiberFin πX x).card : ℝ)⁻¹ • ∑ j ∈ fiberFin πX x, φ (πX j) (Y j)
  rw [hsum_xf, hsum_x, smul_sum, smul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1
  have hind := hindep x f y
  change ((fiberFin (fun j ↦ (πX j, πF j, Y j)) (x, f, y)).card : ℝ) *
      ((fiberFin πX x).card : ℝ) =
    ((fiberFin πXF (x, f)).card : ℝ) * ((fiberFin πXY (x, y)).card : ℝ) at hind
  rw [inv_mul_eq_iff_eq_mul₀ hcxf, mul_comm ((fiberFin πX x).card : ℝ)⁻¹, ← mul_assoc, ← hind,
    mul_assoc, mul_inv_cancel₀ hcx, mul_one]

/-- Under empirical conditional independence ($F \perp Y \mid X$, Remark 5.3), observing $F$
leaves the expected conditional variance of $\varphi(X, Y)$
unchanged: $\mathbb{E}[\mathrm{Var}(\varphi(X, Y) \mid X, F)] =
\mathbb{E}[\mathrm{Var}(\varphi(X, Y) \mid X)]$. -/
theorem empScalarMean_condVarFin_eq_of_condIndep {n : ℕ} {E 𝓧 𝓕 𝓨 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq 𝓧] [DecidableEq 𝓕] [DecidableEq 𝓨]
    (πX : Fin n → 𝓧) (πF : Fin n → 𝓕) (Y : Fin n → 𝓨) (φ : 𝓧 → 𝓨 → E)
    (hindep : ∀ (x : 𝓧) (f : 𝓕) (y : 𝓨),
      ((fiberFin (fun i ↦ (πX i, πF i, Y i)) (x, f, y)).card : ℝ) * (fiberFin πX x).card =
        (fiberFin (fun i ↦ (πX i, πF i)) (x, f)).card *
          (fiberFin (fun i ↦ (πX i, Y i)) (x, y)).card) :
    empScalarMean (condVarFin (fun j ↦ (πX j, πF j)) (fun j ↦ φ (πX j) (Y j))) =
      empScalarMean (condVarFin πX (fun j ↦ φ (πX j) (Y j))) :=
  empMean_condVarFin_eq_of_uninformative (fun j ↦ (πX j, πF j)) Prod.fst
    (fun j ↦ φ (πX j) (Y j)) (condExpFin_pair_eq_of_condIndep πX πF Y φ hindep)

end ConditionalIndependence

end Papers.arxiv_2601_21470
