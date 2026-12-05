module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Basic

/-!
# Maximum-Caliber Deviations, Constrained Path Ensembles, and Derived Priors

Formalization of Sections 5.1.2–5.1.3 (`5-IIT-FEP/5_IIT_FEP.tex`) of `arXiv:2605.12536v1`,
developing the Maximum-Caliber (MaxCal) deviations framework for stochastic transition networks,
constrained input and output path ensembles, and derived Bayesian priors (Section 5.1.4 partitioned
networks live in `Papers.arxiv_2605_12536.PartitionedNetworks`):

1. **Transition action functional (Section 5.1.2)**:
   $\mathcal{A}(x, y) = -\log \bm{P}(x, y) - h(x)$, its relation to the unconstrained MaxCal
   path probability $-\log(\mu_{\bm{P}}(x)\bm{P}(x, y)) = \mathcal{A}(x, y) + \log \kappa(\bm{P})$,
   and vanishing row expectation $\sum_y \bm{P}(x, y)\mathcal{A}(x, y) = 0$.
2. **Constrained MaxCal ensembles, derived priors, and perplexity law (Section 5.1.3)**:
   input-constrained MaxCal distributions $\hat{\mu}_c$ and $\mu_c = \delta_{y_0} \otimes
   \hat{\mu}_c$, output-constrained posterior $\mu_{c'}(x \mid v_0) \propto e^{h_W(x; v_0)}$ and
   its variational optimality, the derived prior $\mu_d(x) = e^{h_W(x; v_0) - \log P_V(x, v_0)} /
   \kappa_d$ as a $\beta = +1$ Gibbs distribution satisfying Bayes' theorem, guarded reserve bound
   $\log \kappa_d \le \log \kappa$, and proportionality of $\mu_d(x)$ to the cross-perplexity
   $\prod_y \bm{P}(x, y)^{-\bm{P}_d(x, y)}$.

## Main declarations

- `Papers.arxiv_2605_12536.transitionAction`,
  `Papers.arxiv_2605_12536.neg_log_pathEnsemble_maxCalInputDist`,
  `Papers.arxiv_2605_12536.expected_transitionAction_eq_zero`.
- `Papers.arxiv_2605_12536.constrainedInputMaxCal`,
  `Papers.arxiv_2605_12536.pathEntropy_le_pathEntropy_constrainedInputMaxCal`,
  `Papers.arxiv_2605_12536.constrainedOutputPosterior`,
  `Papers.arxiv_2605_12536.constrainedPosteriorPathEntropy_le`,
  `Papers.arxiv_2605_12536.derivedPrior`,
  `Papers.arxiv_2605_12536.derivedPrior_eq_gibbs`,
  `Papers.arxiv_2605_12536.log_derivedPriorPartition_le_log_maxCalPartition`,
  `Papers.arxiv_2605_12536.derivedPrior_bayes_posterior`,
  `Papers.arxiv_2605_12536.derivedPrior_eq_crossPerplexity_div`.

## Source correspondence

Corresponds to Sections 5.1.2–5.1.3 (`5-IIT-FEP/5_IIT_FEP.tex`) of `arXiv:2605.12536v1`:
`\label{action}`,
`\label{MaxCalLaw}`.

## Formalization notes

See `Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for Section 5.1 discrepancies: Discrepancy 5
(`5_IIT_FEP.tex:87, 201`, Gibbs inverse temperature `$\beta = -1$` vs `$\beta = +1$`) and
Discrepancy 6 (`5_IIT_FEP.tex:264`, reserve inequality `$\log \kappa_d \le \log \kappa$`
requiring `$P_V(\bm{x}^t, \bm{v}^{t+1}) = 1$`).
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 1. Section 5.1.2: Transition Action Functional -/

section TransitionAction

variable {X Y : Type*}

/-- The single-step transition action functional
$\mathcal{A}(x, y) = -\log \bm{P}(x, y) - h(x)$ measuring the gap between the realized negative
log-transition probability and the expected row conditional entropy. -/
def transitionAction [Fintype Y] (P : Matrix X Y ℝ) (x : X) (y : Y) : ℝ :=
  -Real.log (P x y) - rowCondEntropy P x

/-- Unfolding lemma for `transitionAction`. -/
lemma transitionAction_def [Fintype Y] (P : Matrix X Y ℝ) (x : X) (y : Y) :
    transitionAction P x y = -Real.log (P x y) - rowCondEntropy P x := by rfl

@[grind =]
lemma transitionAction_apply [Fintype Y] (P : Matrix X Y ℝ) (x : X) (y : Y) :
    transitionAction P x y = -Real.log (P x y) - rowCondEntropy P x := by rfl

/-- For any transition with $\bm{P}(x, y) > 0$, the negative log-probability under the
unconstrained MaxCal path ensemble $\mu_{\bm{P}} \times \bm{P}$ decomposes into the transition
action plus $\log \kappa(\bm{P})$ (`\label{action}`, footnote 1). -/
theorem neg_log_pathEnsemble_maxCalInputDist [Fintype X] [Fintype Y] [Nonempty X]
    (P : Matrix X Y ℝ) (x : X) {y : Y} (hPxy : 0 < P x y) :
    -Real.log (pathEnsemble (maxCalInputDist P) P (x, y)) =
      transitionAction P x y + Real.log (maxCalPartition P) := by
  rw [pathEnsemble_apply, Real.log_mul (maxCalInputDist_ne_zero P x) hPxy.ne',
    log_maxCalInputDist P x, transitionAction_def]
  ring

/-- Equivalent scalar form of `neg_log_pathEnsemble_maxCalInputDist`:
$-\log(\mu_{\bm{P}}(x) \bm{P}(x, y)) = \mathcal{A}(x, y) + \log \kappa(\bm{P})$. -/
theorem neg_log_maxCalInputDist_mul [Fintype X] [Fintype Y] [Nonempty X]
    (P : Matrix X Y ℝ) (x : X) {y : Y} (hPxy : 0 < P x y) :
    -Real.log (maxCalInputDist P x * P x y) =
      transitionAction P x y + Real.log (maxCalPartition P) :=
  neg_log_pathEnsemble_maxCalInputDist P x hPxy

/-- The expected transition action under any row $\bm{P}(x, \cdot)$ of a row-stochastic matrix
vanishes: $\sum_y \bm{P}(x, y) \mathcal{A}(x, y) = 0$. -/
theorem expected_transitionAction_eq_zero [Fintype Y] {P : Matrix X Y ℝ}
    (hP : IsStochasticMatrix P) (x : X) :
    ∑ y : Y, P x y * transitionAction P x y = 0 := by
  simp_rw [transitionAction_def, mul_sub, mul_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hP.row_sum x, one_mul,
    rowCondEntropy_def, finiteShannonEntropy_def]
  ring

end TransitionAction

/-! ### 2. Section 5.1.3: Constrained MaxCal Ensembles, Derived Priors, and Perplexity Law -/

section ConstrainedMaxCal

variable {X Y_in Z_in Y_out V_out W_out : Type*}

/-- Restrict the input domain of a stochastic matrix on $Y_{\mathrm{in}} \times Z_{\mathrm{in}}$
to the slice $\{y_0\} \times Z_{\mathrm{in}}$. -/
def inputSliceMatrix (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    Matrix Z_in Y_out ℝ :=
  fun z y ↦ P (y₀, z) y

private lemma isStochasticMatrix_inputSliceMatrix [Fintype Y_out]
    {P : Matrix (Y_in × Z_in) Y_out ℝ} (hP : IsStochasticMatrix P) (y₀ : Y_in) :
    IsStochasticMatrix (inputSliceMatrix P y₀) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun z y ↦ hP.nonneg (y₀, z) y, fun z ↦ hP.row_sum (y₀, z)⟩

/-- The input-constrained MaxCal partition constant
$\kappa_c = \sum_{z \in Z_{\mathrm{in}}} e^{h(y_0, z)}$ under input constraint
$c \equiv (\bm{Y}^t = y_0)$. -/
def constrainedInputPartition [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) : ℝ :=
  ∑ z : Z_in, Real.exp (rowCondEntropy P (y₀, z))

/-- Unfolding lemma for `constrainedInputPartition`. -/
lemma constrainedInputPartition_def [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputPartition P y₀ = ∑ z : Z_in, Real.exp (rowCondEntropy P (y₀, z)) := by rfl

private lemma constrainedInputPartition_eq_maxCalPartition_slice [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputPartition P y₀ = maxCalPartition (inputSliceMatrix P y₀) := rfl

/-- On a nonempty unconstrained factor $Z_{\mathrm{in}}$, $\kappa_c > 0$. -/
theorem constrainedInputPartition_pos [Fintype Z_in] [Nonempty Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    0 < constrainedInputPartition P y₀ :=
  maxCalPartition_pos (inputSliceMatrix P y₀)

/-- Restricting the input space to $\{y_0\} \times Z_{\mathrm{in}}$ decreases the MaxCal
partition constant: $\kappa_c \le \kappa(\bm{P})$. -/
theorem constrainedInputPartition_le_maxCalPartition [Fintype Y_in] [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputPartition P y₀ ≤ maxCalPartition P := by
  rw [maxCalPartition_def, Fintype.sum_prod_type, constrainedInputPartition_def]
  exact Finset.single_le_sum
    (f := fun y : Y_in ↦ ∑ z : Z_in, Real.exp (rowCondEntropy P (y, z)))
    (fun y _ ↦ Finset.sum_nonneg fun z _ ↦ (Real.exp_pos _).le)
    (Finset.mem_univ y₀)

/-- The input-constrained MaxCal marginal distribution
$\hat{\mu}_c(z) = e^{h(y_0, z)} / \kappa_c$ over $Z_{\mathrm{in}}$. -/
def constrainedInputMarginal [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) (z : Z_in) : ℝ :=
  Real.exp (rowCondEntropy P (y₀, z)) / constrainedInputPartition P y₀

/-- Unfolding lemma for `constrainedInputMarginal`. -/
lemma constrainedInputMarginal_def [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputMarginal P y₀ =
      fun z ↦ Real.exp (rowCondEntropy P (y₀, z)) / constrainedInputPartition P y₀ := by rfl

@[grind =]
lemma constrainedInputMarginal_apply [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) (z : Z_in) :
    constrainedInputMarginal P y₀ z =
      Real.exp (rowCondEntropy P (y₀, z)) / constrainedInputPartition P y₀ := by rfl

private lemma constrainedInputMarginal_eq_maxCalInputDist_slice [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputMarginal P y₀ = maxCalInputDist (inputSliceMatrix P y₀) := rfl

/-- On a nonempty factor $Z_{\mathrm{in}}$, `constrainedInputMarginal P y₀` is a probability
distribution. -/
theorem isProbDist_constrainedInputMarginal [Fintype Z_in] [Nonempty Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    IsProbDist (constrainedInputMarginal P y₀) :=
  isProbDist_maxCalInputDist (inputSliceMatrix P y₀)

/-- The full input-constrained MaxCal distribution
$\mu_c(y, z) = \delta_{y, y_0} \hat{\mu}_c(z)$ on $Y_{\mathrm{in}} \times Z_{\mathrm{in}}$. -/
def constrainedInputMaxCal [DecidableEq Y_in] [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) (yz : Y_in × Z_in) : ℝ :=
  if yz.1 = y₀ then constrainedInputMarginal P y₀ yz.2 else 0

/-- Unfolding lemma for `constrainedInputMaxCal`. -/
lemma constrainedInputMaxCal_def [DecidableEq Y_in] [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    constrainedInputMaxCal P y₀ =
      fun yz ↦ if yz.1 = y₀ then constrainedInputMarginal P y₀ yz.2 else 0 := by rfl

@[grind =]
lemma constrainedInputMaxCal_apply [DecidableEq Y_in] [Fintype Z_in] [Fintype Y_out]
    (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) (y : Y_in) (z : Z_in) :
    constrainedInputMaxCal P y₀ (y, z) =
      if y = y₀ then constrainedInputMarginal P y₀ z else 0 := by rfl

private lemma finiteShannonEntropy_of_supported_slice [Fintype Y_in] [Fintype Z_in]
    {ρ : Y_in × Z_in → ℝ} {y₀ : Y_in} (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0) :
    finiteShannonEntropy ρ = finiteShannonEntropy (fun z ↦ ρ (y₀, z)) := by
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def, Fintype.sum_prod_type]
  congr 1
  exact Fintype.sum_eq_single y₀ fun y hy ↦
    Finset.sum_eq_zero fun z _ ↦ by simp [hsupp y z hy]

private lemma condPathEntropy_of_supported_slice [Fintype Y_in] [Fintype Z_in] [Fintype Y_out]
    {ρ : Y_in × Z_in → ℝ} {y₀ : Y_in} (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0)
    (P : Matrix (Y_in × Z_in) Y_out ℝ) :
    condPathEntropy ρ P = condPathEntropy (fun z ↦ ρ (y₀, z)) (inputSliceMatrix P y₀) := by
  rw [condPathEntropy_def, condPathEntropy_def, Fintype.sum_prod_type]
  exact Fintype.sum_eq_single y₀ fun y hy ↦
    Finset.sum_eq_zero fun z _ ↦ by simp [hsupp y z hy]

private lemma pathEntropy_of_supported_slice [Fintype Y_in] [Fintype Z_in] [Fintype Y_out]
    {ρ : Y_in × Z_in → ℝ} {y₀ : Y_in} (hρ : ∀ x, 0 ≤ ρ x)
    (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0)
    {P : Matrix (Y_in × Z_in) Y_out ℝ} (hP : IsStochasticMatrix P) :
    pathEntropy ρ P = pathEntropy (fun z ↦ ρ (y₀, z)) (inputSliceMatrix P y₀) := by
  rw [pathEntropy_eq_add hρ hP,
    pathEntropy_eq_add (fun z ↦ hρ (y₀, z)) (isStochasticMatrix_inputSliceMatrix hP y₀),
    finiteShannonEntropy_of_supported_slice hsupp, condPathEntropy_of_supported_slice hsupp]

private lemma isProbDist_slice_of_supported [Fintype Y_in] [Fintype Z_in]
    {ρ : Y_in × Z_in → ℝ} {y₀ : Y_in} (hρ : IsProbDist ρ)
    (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0) :
    IsProbDist (fun z ↦ ρ (y₀, z)) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ hρ.nonneg (y₀, z), ?_⟩
  have hsum := hρ.sum_eq_one
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_single y₀ (fun y hy ↦ Finset.sum_eq_zero fun z _ ↦ hsupp y z hy)] at hsum
  exact hsum

/-- On a nonempty factor $Z_{\mathrm{in}}$, $\mu_c = \delta_{y_0} \otimes \hat{\mu}_c$ is a
probability distribution on $Y_{\mathrm{in}} \times Z_{\mathrm{in}}$. -/
theorem isProbDist_constrainedInputMaxCal [DecidableEq Y_in] [Fintype Y_in] [Fintype Z_in]
    [Nonempty Z_in] [Fintype Y_out] (P : Matrix (Y_in × Z_in) Y_out ℝ) (y₀ : Y_in) :
    IsProbDist (constrainedInputMaxCal P y₀) := by
  have hm := isProbDist_constrainedInputMarginal P y₀
  rw [isProbDist_iff]
  refine ⟨fun ⟨y, z⟩ ↦ by
    rw [constrainedInputMaxCal_apply]
    split_ifs
    · exact hm.nonneg z
    · exact le_refl 0, ?_⟩
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_single y₀ (fun y hy ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [constrainedInputMaxCal_apply, ite_eq_right hy])]
  simp_rw [constrainedInputMaxCal_apply, ite_true]
  exact hm.sum_eq_one

/-- The path entropy of the input-constrained MaxCal ensemble $\mu_c \times \bm{P}$ equals
$\log \kappa_c$. -/
theorem pathEntropy_constrainedInputMaxCal [DecidableEq Y_in] [Fintype Y_in] [Fintype Z_in]
    [Nonempty Z_in] [Fintype Y_out] {P : Matrix (Y_in × Z_in) Y_out ℝ}
    (hP : IsStochasticMatrix P) (y₀ : Y_in) :
    pathEntropy (constrainedInputMaxCal P y₀) P = Real.log (constrainedInputPartition P y₀) := by
  have hsupp : ∀ y z, y ≠ y₀ → constrainedInputMaxCal P y₀ (y, z) = 0 := fun y z hy ↦ by
    rw [constrainedInputMaxCal_apply, ite_eq_right hy]
  rw [pathEntropy_of_supported_slice (isProbDist_constrainedInputMaxCal P y₀).nonneg hsupp hP]
  have hslice : (fun z ↦ constrainedInputMaxCal P y₀ (y₀, z)) =
      maxCalInputDist (inputSliceMatrix P y₀) := by
    ext z
    rw [constrainedInputMaxCal_apply]
    simp only [ite_true]
    rw [constrainedInputMarginal_eq_maxCalInputDist_slice, maxCalInputDist_apply]
  rw [hslice, pathEntropy_maxCalInputDist (isStochasticMatrix_inputSliceMatrix hP y₀),
    constrainedInputPartition_eq_maxCalPartition_slice]

/-- **Variational maximality of the input-constrained MaxCal distribution**:
among all probability distributions $\rho$ on $Y_{\mathrm{in}} \times Z_{\mathrm{in}}$ supported on
$\{y_0\} \times Z_{\mathrm{in}}$, $\mathcal{H}^\rho(\mathcal{G}) \le
\mathcal{H}^{\mu_c}(\mathcal{G}) = \log \kappa_c$. -/
theorem pathEntropy_le_pathEntropy_constrainedInputMaxCal [DecidableEq Y_in] [Fintype Y_in]
    [Fintype Z_in] [Nonempty Z_in] [Fintype Y_out] {ρ : Y_in × Z_in → ℝ}
    {P : Matrix (Y_in × Z_in) Y_out ℝ} {y₀ : Y_in} (hρ : IsProbDist ρ)
    (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0) (hP : IsStochasticMatrix P) :
    pathEntropy ρ P ≤ pathEntropy (constrainedInputMaxCal P y₀) P := by
  rw [pathEntropy_constrainedInputMaxCal hP y₀,
    pathEntropy_of_supported_slice hρ.nonneg hsupp hP,
    constrainedInputPartition_eq_maxCalPartition_slice]
  exact pathEntropy_le_log_maxCalPartition (isProbDist_slice_of_supported hρ hsupp)
    (isStochasticMatrix_inputSliceMatrix hP y₀)

/-- **Uniqueness of the input-constrained MaxCal maximizer**:
for any probability distribution $\rho$ on $Y_{\mathrm{in}} \times Z_{\mathrm{in}}$ supported on
$\{y_0\} \times Z_{\mathrm{in}}$, $\mathcal{H}^\rho(\mathcal{G}) =
\mathcal{H}^{\mu_c}(\mathcal{G})$ if and only if $\rho = \mu_c$. -/
theorem pathEntropy_eq_pathEntropy_constrainedInputMaxCal_iff [DecidableEq Y_in] [Fintype Y_in]
    [Fintype Z_in] [Nonempty Z_in] [Fintype Y_out] {ρ : Y_in × Z_in → ℝ}
    {P : Matrix (Y_in × Z_in) Y_out ℝ} {y₀ : Y_in} (hρ : IsProbDist ρ)
    (hsupp : ∀ y z, y ≠ y₀ → ρ (y, z) = 0) (hP : IsStochasticMatrix P) :
    pathEntropy ρ P = pathEntropy (constrainedInputMaxCal P y₀) P ↔
      ρ = constrainedInputMaxCal P y₀ := by
  have hP_slice := isStochasticMatrix_inputSliceMatrix hP y₀
  have hρ_slice := isProbDist_slice_of_supported hρ hsupp
  rw [pathEntropy_constrainedInputMaxCal hP y₀,
    pathEntropy_of_supported_slice hρ.nonneg hsupp hP,
    constrainedInputPartition_eq_maxCalPartition_slice,
    ← pathEntropy_maxCalInputDist hP_slice, eq_comm]
  have hinfo :
      pathEntropy (maxCalInputDist (inputSliceMatrix P y₀)) (inputSliceMatrix P y₀) -
        pathEntropy (fun z ↦ ρ (y₀, z)) (inputSliceMatrix P y₀) =
      stochasticInfo (fun z ↦ ρ (y₀, z)) (inputSliceMatrix P y₀) := rfl
  rw [← sub_eq_zero, hinfo, stochasticInfo_eq_zero_iff hρ_slice hP_slice]
  constructor
  · intro h
    ext ⟨y, z⟩
    by_cases hy : y = y₀
    · subst hy
      rw [constrainedInputMaxCal_apply]
      simp only [ite_true, constrainedInputMarginal_eq_maxCalInputDist_slice]
      exact congrFun h z
    · rw [constrainedInputMaxCal_apply]
      simp only [hy, ite_false]
      exact hsupp y z hy
  · intro h
    ext z
    have hz := congrFun h (y₀, z)
    rw [constrainedInputMaxCal_apply] at hz
    simp only [ite_true, constrainedInputMarginal_eq_maxCalInputDist_slice] at hz
    exact hz

/-- The marginal output probability $P_V(x, v_0) = \sum_{w \in W_{\mathrm{out}}} P(x, (v_0, w))$
of observing $v_0 \in V_{\mathrm{out}}$ from input state $x \in X$. -/
def outputMarginalProb [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (x : X) (v₀ : V_out) : ℝ :=
  ∑ w : W_out, P x (v₀, w)

/-- Unfolding lemma for `outputMarginalProb`. -/
lemma outputMarginalProb_def [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (x : X) (v₀ : V_out) :
    outputMarginalProb P x v₀ = ∑ w : W_out, P x (v₀, w) := by rfl

@[grind =]
lemma outputMarginalProb_apply [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (x : X) (v₀ : V_out) :
    outputMarginalProb P x v₀ = ∑ w : W_out, P x (v₀, w) := by rfl

/-- The conditional output distribution
$P_W(x, w \mid v_0) = P(x, (v_0, w)) / P_V(x, v_0)$ on $W_{\mathrm{out}}$. -/
def condOutputDist [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out)
    (x : X) (w : W_out) : ℝ :=
  P x (v₀, w) / outputMarginalProb P x v₀

/-- Unfolding lemma for `condOutputDist`. -/
lemma condOutputDist_def [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) :
    condOutputDist P v₀ x = fun w ↦ P x (v₀, w) / outputMarginalProb P x v₀ := by rfl

@[grind =]
lemma condOutputDist_apply [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out)
    (x : X) (w : W_out) :
    condOutputDist P v₀ x w = P x (v₀, w) / outputMarginalProb P x v₀ := by rfl

/-- Whenever row $x$ is nonnegative and $P_V(x, v_0) > 0$, `condOutputDist P v₀ x` is a
probability distribution on $W_{\mathrm{out}}$. -/
theorem isProbDist_condOutputDist [Fintype W_out] {P : Matrix X (V_out × W_out) ℝ}
    {v₀ : V_out} {x : X} (hnn : ∀ w, 0 ≤ P x (v₀, w)) (hpos : 0 < outputMarginalProb P x v₀) :
    IsProbDist (condOutputDist P v₀ x) := by
  rw [isProbDist_iff]
  refine ⟨fun w ↦ div_nonneg (hnn w) hpos.le, ?_⟩
  simp_rw [condOutputDist_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- The full output-constrained conditional distribution
$P_d(x, (v, w)) = \mathbf{1}_{v = v_0} P_W(x, w \mid v_0)$ on $V_{\mathrm{out}} \times
W_{\mathrm{out}}$. -/
def fullCondOutputDist [DecidableEq V_out] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) (vw : V_out × W_out) : ℝ :=
  if vw.1 = v₀ then condOutputDist P v₀ x vw.2 else 0

/-- Unfolding lemma for `fullCondOutputDist`. -/
lemma fullCondOutputDist_def [DecidableEq V_out] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) :
    fullCondOutputDist P v₀ x =
      fun vw ↦ if vw.1 = v₀ then condOutputDist P v₀ x vw.2 else 0 := by rfl

@[grind =]
lemma fullCondOutputDist_apply [DecidableEq V_out] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) (v : V_out) (w : W_out) :
    fullCondOutputDist P v₀ x (v, w) =
      if v = v₀ then condOutputDist P v₀ x w else 0 := by rfl

/-- Whenever row $x$ is nonnegative on $\{v_0\} \times W_{\mathrm{out}}$ and $P_V(x, v_0) > 0$,
`fullCondOutputDist P v₀ x` is a probability distribution on
$V_{\mathrm{out}} \times W_{\mathrm{out}}$. -/
theorem isProbDist_fullCondOutputDist [DecidableEq V_out] [Fintype V_out] [Fintype W_out]
    {P : Matrix X (V_out × W_out) ℝ} {v₀ : V_out} {x : X}
    (hnn : ∀ w, 0 ≤ P x (v₀, w)) (hpos : 0 < outputMarginalProb P x v₀) :
    IsProbDist (fullCondOutputDist P v₀ x) := by
  have hc := isProbDist_condOutputDist hnn hpos
  rw [isProbDist_iff]
  refine ⟨fun ⟨v, w⟩ ↦ by
    rw [fullCondOutputDist_apply]
    split_ifs
    · exact hc.nonneg w
    · exact le_refl 0, ?_⟩
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_single v₀ (fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by
      rw [fullCondOutputDist_apply, ite_eq_right hv])]
  simp_rw [fullCondOutputDist_apply, ite_true]
  exact hc.sum_eq_one

/-- The conditional output entropy $h_W(x; v_0) = \mathcal{H}(P_W(x, \cdot \mid v_0))$ of the
unconstrained output factor $W_{\mathrm{out}}$ given input $x$ and observed output $v_0$. -/
def condOutputEntropy [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) : ℝ :=
  finiteShannonEntropy (condOutputDist P v₀ x)

/-- Unfolding lemma for `condOutputEntropy`. -/
lemma condOutputEntropy_def [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (v₀ : V_out) (x : X) :
    condOutputEntropy P v₀ x = finiteShannonEntropy (condOutputDist P v₀ x) := by rfl

/-- The Shannon entropy of $P_d(x, \cdot)$ on $V_{\mathrm{out}} \times W_{\mathrm{out}}$ coincides
with $h_W(x; v_0)$. -/
theorem finiteShannonEntropy_fullCondOutputDist [DecidableEq V_out] [Fintype V_out] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (x : X) :
    finiteShannonEntropy (fullCondOutputDist P v₀ x) = condOutputEntropy P v₀ x := by
  rw [condOutputEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    Fintype.sum_prod_type]
  congr 1
  rw [Fintype.sum_eq_single v₀ (fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by
    rw [fullCondOutputDist_apply, ite_eq_right hv, zero_mul])]
  simp only [fullCondOutputDist_apply, ite_true]

/-- The output-constrained posterior partition constant
$Z_{c'}(S, v_0) = \sum_{x \in S} e^{h_W(x; v_0)}$ over a support $S \subseteq X$. -/
def constrainedOutputPosteriorPartition [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) : ℝ :=
  ∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x)

/-- Unfolding lemma for `constrainedOutputPosteriorPartition`. -/
lemma constrainedOutputPosteriorPartition_def [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) :
    constrainedOutputPosteriorPartition P S v₀ =
      ∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x) := by rfl

/-- For any nonempty support $S \subseteq X$, `constrainedOutputPosteriorPartition P S v₀ > 0`. -/
theorem constrainedOutputPosteriorPartition_pos [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out) :
    0 < constrainedOutputPosteriorPartition P S v₀ :=
  Finset.sum_pos (fun x _ ↦ Real.exp_pos (condOutputEntropy P v₀ x)) hS

/-- The output-constrained MaxCal posterior distribution
$\mu_{c'}(x \mid v_0) = \mathbf{1}_{x \in S} e^{h_W(x; v_0)} / \sum_{x' \in S} e^{h_W(x'; v_0)}$
over a support $S \subseteq X$ (Section 5.1.3, Eq. 5.5). -/
def constrainedOutputPosterior [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) (x : X) : ℝ :=
  if x ∈ S then
    Real.exp (condOutputEntropy P v₀ x) / constrainedOutputPosteriorPartition P S v₀
  else 0

/-- Unfolding lemma for `constrainedOutputPosterior`. -/
lemma constrainedOutputPosterior_def [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) :
    constrainedOutputPosterior P S v₀ = fun x ↦
      if x ∈ S then
        Real.exp (condOutputEntropy P v₀ x) / constrainedOutputPosteriorPartition P S v₀
      else 0 := by rfl

@[grind =]
lemma constrainedOutputPosterior_apply [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) (x : X) :
    constrainedOutputPosterior P S v₀ x =
      if x ∈ S then
        Real.exp (condOutputEntropy P v₀ x) / constrainedOutputPosteriorPartition P S v₀
      else 0 := by rfl

/-- For any nonempty support $S \subseteq X$, `constrainedOutputPosterior P S v₀` is a probability
distribution on $X$. -/
theorem isProbDist_constrainedOutputPosterior [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out) :
    IsProbDist (constrainedOutputPosterior P S v₀) := by
  have hZ := constrainedOutputPosteriorPartition_pos P hS v₀
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by
    rw [constrainedOutputPosterior_apply]
    split_ifs
    · exact (div_pos (Real.exp_pos _) hZ).le
    · exact le_refl 0, ?_⟩
  simp_rw [constrainedOutputPosterior_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- Constrained posterior path entropy
$\mathcal{H}^\rho(\mathcal{G} \mid v_0) = \mathcal{H}(\rho) + \sum_{x \in X} \rho(x) h_W(x; v_0)$
(Section 5.1.3, Eq. 5.5). -/
def constrainedPosteriorPathEntropy [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (ρ : X → ℝ) : ℝ :=
  finiteShannonEntropy ρ + ∑ x : X, ρ x * condOutputEntropy P v₀ x

/-- Unfolding lemma for `constrainedPosteriorPathEntropy`. -/
lemma constrainedPosteriorPathEntropy_def [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) (ρ : X → ℝ) :
    constrainedPosteriorPathEntropy P v₀ ρ =
      finiteShannonEntropy ρ + ∑ x : X, ρ x * condOutputEntropy P v₀ x := by rfl

/-- The constrained posterior path entropy of $\mu_{c'}(\cdot \mid v_0)$ over a nonempty support
$S \subseteq X$ equals $\log \sum_{x \in S} e^{h_W(x; v_0)}$. -/
theorem constrainedPosteriorPathEntropy_constrainedOutputPosterior
    [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out) :
    constrainedPosteriorPathEntropy P v₀ (constrainedOutputPosterior P S v₀) =
      Real.log (constrainedOutputPosteriorPartition P S v₀) := by
  have hZ := constrainedOutputPosteriorPartition_pos P hS v₀
  rw [constrainedPosteriorPathEntropy_def, finiteShannonEntropy_def]
  have hterm : ∀ x : X,
      -(constrainedOutputPosterior P S v₀ x * Real.log (constrainedOutputPosterior P S v₀ x)) +
        constrainedOutputPosterior P S v₀ x * condOutputEntropy P v₀ x =
      constrainedOutputPosterior P S v₀ x *
        Real.log (constrainedOutputPosteriorPartition P S v₀) := fun x ↦ by
    by_cases hx : x ∈ S
    · have hlog : Real.log (constrainedOutputPosterior P S v₀ x) =
          condOutputEntropy P v₀ x - Real.log (constrainedOutputPosteriorPartition P S v₀) := by
        simp only [constrainedOutputPosterior_apply, hx, ↓reduceIte,
          Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      rw [hlog]; ring
    · have h0 : constrainedOutputPosterior P S v₀ x = 0 := by
        rw [constrainedOutputPosterior_apply, ite_eq_right hx]
      rw [h0]; ring
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [hterm, ← Finset.sum_mul,
    (isProbDist_constrainedOutputPosterior P hS v₀).sum_eq_one, one_mul]

/-- For any probability distribution $\rho$ on $X$ supported on $S \subseteq X$,
$\log Z_{c'}(S, v_0) - \mathcal{H}^\rho(\mathcal{G} \mid v_0) =
\mathcal{D}(\rho \parallel \mu_{c'}(\cdot \mid v_0))$. -/
theorem log_constrainedOutputPosteriorPartition_sub_eq_discreteKLDiv
    [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out)
    {ρ : X → ℝ} (hρ : IsProbDist ρ) (hsupp : ∀ x, x ∉ S → ρ x = 0) :
    Real.log (constrainedOutputPosteriorPartition P S v₀) -
      constrainedPosteriorPathEntropy P v₀ ρ =
      discreteKLDiv ρ (constrainedOutputPosterior P S v₀) := by
  have hZ := constrainedOutputPosteriorPartition_pos P hS v₀
  rw [constrainedPosteriorPathEntropy_def, finiteShannonEntropy_def, discreteKLDiv_eq_sum]
  have h1 : Real.log (constrainedOutputPosteriorPartition P S v₀) =
      ∑ x : X, ρ x * Real.log (constrainedOutputPosteriorPartition P S v₀) := by
    rw [← Finset.sum_mul, hρ.sum_eq_one, one_mul]
  rw [h1]
  have hsum :
      (∑ x : X, ρ x * Real.log (constrainedOutputPosteriorPartition P S v₀)) -
        (-∑ x : X, ρ x * Real.log (ρ x) + ∑ x : X, ρ x * condOutputEntropy P v₀ x) =
      ∑ x : X, (ρ x * Real.log (constrainedOutputPosteriorPartition P S v₀) +
        ρ x * Real.log (ρ x) - ρ x * condOutputEntropy P v₀ x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hρx : ρ x = 0
  · simp [hρx]
  · have hxS : x ∈ S := by by_contra hnot; exact hρx (hsupp x hnot)
    have hμpos : 0 < constrainedOutputPosterior P S v₀ x := by
      simp only [constrainedOutputPosterior_apply, hxS, ↓reduceIte]
      exact div_pos (Real.exp_pos _) hZ
    have hlogμ : Real.log (constrainedOutputPosterior P S v₀ x) =
        condOutputEntropy P v₀ x - Real.log (constrainedOutputPosteriorPartition P S v₀) := by
      simp only [constrainedOutputPosterior_apply, hxS, ↓reduceIte,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rw [Real.log_div hρx hμpos.ne', hlogμ]
    ring

/-- **Variational maximality of the output-constrained MaxCal posterior** (Section 5.1.3, Eq. 5.5):
for any probability distribution $\rho$ supported on $S$,
$\mathcal{H}^\rho(\mathcal{G} \mid v_0) \le
\mathcal{H}^{\mu_{c'}}(\mathcal{G} \mid v_0) = \log \sum_{x \in S} e^{h_W(x; v_0)}$. -/
theorem constrainedPosteriorPathEntropy_le [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out)
    {ρ : X → ℝ} (hρ : IsProbDist ρ) (hsupp : ∀ x, x ∉ S → ρ x = 0) :
    constrainedPosteriorPathEntropy P v₀ ρ ≤
      constrainedPosteriorPathEntropy P v₀ (constrainedOutputPosterior P S v₀) := by
  rw [constrainedPosteriorPathEntropy_constrainedOutputPosterior P hS v₀]
  have hZ := constrainedOutputPosteriorPartition_pos P hS v₀
  have hkl : 0 ≤ discreteKLDiv ρ (constrainedOutputPosterior P S v₀) :=
    discreteKLDiv_nonneg hρ.nonneg
      (isProbDist_constrainedOutputPosterior P hS v₀).nonneg
      hρ.sum_eq_one (isProbDist_constrainedOutputPosterior P hS v₀).sum_eq_one
      fun x hx ↦ by
        by_cases hxS : x ∈ S
        · simp only [constrainedOutputPosterior_apply, hxS, ↓reduceIte] at hx
          exact False.elim ((div_pos (Real.exp_pos _) hZ).ne' hx)
        · exact hsupp x hxS
  linarith [log_constrainedOutputPosteriorPartition_sub_eq_discreteKLDiv P hS v₀ hρ hsupp]

/-- **Uniqueness of the output-constrained MaxCal posterior maximizer** (Section 5.1.3, Eq. 5.5):
for any probability distribution $\rho$ supported on $S$,
$\mathcal{H}^\rho(\mathcal{G} \mid v_0) = \mathcal{H}^{\mu_{c'}}(\mathcal{G} \mid v_0)$ if and only
if $\rho = \mu_{c'}(\cdot \mid v_0)$. -/
theorem constrainedPosteriorPathEntropy_eq_iff [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) (v₀ : V_out)
    {ρ : X → ℝ} (hρ : IsProbDist ρ) (hsupp : ∀ x, x ∉ S → ρ x = 0) :
    constrainedPosteriorPathEntropy P v₀ ρ =
      constrainedPosteriorPathEntropy P v₀ (constrainedOutputPosterior P S v₀) ↔
      ρ = constrainedOutputPosterior P S v₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hZ := constrainedOutputPosteriorPartition_pos P hS v₀
  have hμ := isProbDist_constrainedOutputPosterior P hS v₀
  have hkl0 : discreteKLDiv ρ (constrainedOutputPosterior P S v₀) = 0 := by
    rw [← log_constrainedOutputPosteriorPartition_sub_eq_discreteKLDiv P hS v₀ hρ hsupp,
      ← constrainedPosteriorPathEntropy_constrainedOutputPosterior P hS v₀, heq, sub_self]
  have hq_pos : ∀ x ∈ S, 0 < constrainedOutputPosterior P S v₀ x := fun x hxS ↦ by
    simp only [constrainedOutputPosterior_apply, hxS, ↓reduceIte]
    exact div_pos (Real.exp_pos _) hZ
  let q := constrainedOutputPosterior P S v₀
  have hterm_nn : ∀ x : X, 0 ≤ ρ x * Real.log (ρ x / q x) - (ρ x - q x) := fun x ↦ by
    by_cases hρx : ρ x = 0
    · simp only [hρx, zero_mul, zero_sub, sub_neg_eq_add, zero_add]
      exact hμ.nonneg x
    · have hxS : x ∈ S := by by_contra hnot; exact hρx (hsupp x hnot)
      have hqx : 0 < q x := hq_pos x hxS
      have hρ_pos : 0 < ρ x := lt_of_le_of_ne (hρ.nonneg x) (Ne.symm hρx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hρ_pos)
      rw [show Real.log (q x / ρ x) = -Real.log (ρ x / q x) by rw [← inv_div, Real.log_inv]]
        at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hρ_pos.le
      have hsimp : ρ x * (q x / ρ x - 1) = q x - ρ x := by field_simp [hρ_pos.ne']
      linarith
  have hsum_zero : ∑ x : X, (ρ x * Real.log (ρ x / q x) - (ρ x - q x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hkl0,
      hρ.sum_eq_one, hμ.sum_eq_one, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum_zero
  ext x
  have hx := hall x (Finset.mem_univ x)
  by_cases hρx : ρ x = 0
  · simp [hρx] at hx
    linarith [hμ.nonneg x]
  · have hxS : x ∈ S := by by_contra hnot; exact hρx (hsupp x hnot)
    have hqx : 0 < q x := hq_pos x hxS
    have hρ_pos : 0 < ρ x := lt_of_le_of_ne (hρ.nonneg x) (Ne.symm hρx)
    have hlog_eq : Real.log (q x / ρ x) = q x / ρ x - 1 := by
      rw [show Real.log (q x / ρ x) = -Real.log (ρ x / q x) by rw [← inv_div, Real.log_inv]]
      have hdiv : ρ x * (q x / ρ x - 1) = q x - ρ x := by field_simp [hρ_pos.ne']
      nlinarith
    have hrat : q x / ρ x = 1 := by
      by_contra hne
      have hsub_ne : q x / ρ x - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt := Real.add_one_lt_exp hsub_ne
      have hexp : Real.exp (q x / ρ x - 1) = q x / ρ x := by
        rw [← hlog_eq, Real.exp_log (div_pos hqx hρ_pos)]
      linarith
    exact ((div_eq_one_iff_eq hρ_pos.ne').mp hrat).symm

/-- The energy function $E_d(x) = \log P_V(x, v_0) - h_W(x; v_0)$ of the derived MaxCal prior
$\mu_d$. -/
def derivedPriorEnergy [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (v₀ : V_out) (x : X) : ℝ :=
  Real.log (outputMarginalProb P x v₀) - condOutputEntropy P v₀ x

/-- Unfolding lemma for `derivedPriorEnergy`. -/
lemma derivedPriorEnergy_def [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (v₀ : V_out) (x : X) :
    derivedPriorEnergy P v₀ x =
      Real.log (outputMarginalProb P x v₀) - condOutputEntropy P v₀ x := by rfl

/-- The partition constant
$\kappa_d = \sum_{x \in \mathrm{Supp}(d)} \frac{\exp(h_W(x; v_0))}{P_V(x, v_0)}$ of the derived
MaxCal prior over support $S = \mathrm{Supp}(d)$. -/
def derivedPriorPartition [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (S : Finset X) (v₀ : V_out) : ℝ :=
  ∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x) / outputMarginalProb P x v₀

/-- Unfolding lemma for `derivedPriorPartition`. -/
lemma derivedPriorPartition_def [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (S : Finset X) (v₀ : V_out) :
    derivedPriorPartition P S v₀ =
      ∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x) / outputMarginalProb P x v₀ := by rfl

/-- When $S$ is nonempty and $P_V(x, v_0) > 0$ on $S$, $\kappa_d > 0$. -/
theorem derivedPriorPartition_pos [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hpos : ∀ x ∈ S, 0 < outputMarginalProb P x v₀) :
    0 < derivedPriorPartition P S v₀ :=
  Finset.sum_pos (fun x hx ↦ div_pos (Real.exp_pos _) (hpos x hx)) hS

/-- The **Derived MaxCal Prior**
$\mu_d(x) = \mathbf{1}_{x \in S} \frac{\exp(h_W(x; v_0) - \log P_V(x, v_0))}{\kappa_d}$ over
support $S = \mathrm{Supp}(d)$. -/
def derivedPrior [DecidableEq X] [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (S : Finset X) (v₀ : V_out) (x : X) : ℝ :=
  if x ∈ S then
    Real.exp (condOutputEntropy P v₀ x - Real.log (outputMarginalProb P x v₀)) /
      derivedPriorPartition P S v₀
  else 0

/-- Unfolding lemma for `derivedPrior`. -/
lemma derivedPrior_def [DecidableEq X] [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (S : Finset X) (v₀ : V_out) :
    derivedPrior P S v₀ = fun x ↦
      if x ∈ S then
        Real.exp (condOutputEntropy P v₀ x - Real.log (outputMarginalProb P x v₀)) /
          derivedPriorPartition P S v₀
      else 0 := by rfl

@[grind =]
lemma derivedPrior_apply [DecidableEq X] [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    (S : Finset X) (v₀ : V_out) (x : X) :
    derivedPrior P S v₀ x =
      if x ∈ S then
        Real.exp (condOutputEntropy P v₀ x - Real.log (outputMarginalProb P x v₀)) /
          derivedPriorPartition P S v₀
      else 0 := by rfl

/-- For any $x \in S$ with $P_V(x, v_0) > 0$,
$\mu_d(x) = \frac{\exp(h_W(x; v_0)) / P_V(x, v_0)}{\kappa_d}$. -/
theorem derivedPrior_eq_div_outputMarginalProb [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (S : Finset X) (v₀ : V_out) {x : X}
    (hx : x ∈ S) (hpos : 0 < outputMarginalProb P x v₀) :
    derivedPrior P S v₀ x =
      (Real.exp (condOutputEntropy P v₀ x) / outputMarginalProb P x v₀) /
        derivedPriorPartition P S v₀ := by
  simp only [derivedPrior_apply, hx, ↓reduceIte, Real.exp_sub, Real.exp_log hpos]

/-- When $S$ is nonempty and $P_V(x, v_0) > 0$ on $S$, the derived prior $\mu_d$ is a probability
distribution on $X$. -/
theorem isProbDist_derivedPrior [DecidableEq X] [Fintype X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hpos : ∀ x ∈ S, 0 < outputMarginalProb P x v₀) :
    IsProbDist (derivedPrior P S v₀) := by
  have hκ := derivedPriorPartition_pos P hS hpos
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by
    rw [derivedPrior_apply]
    split_ifs
    · exact (div_pos (Real.exp_pos _) hκ).le
    · exact le_refl 0, ?_⟩
  have hsum : ∑ x : X, derivedPrior P S v₀ x = ∑ x ∈ S, derivedPrior P S v₀ x :=
    (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      rw [derivedPrior_apply, ite_eq_right hx]).symm
  rw [hsum]
  have hcongr : ∑ x ∈ S, derivedPrior P S v₀ x =
      (∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x) / outputMarginalProb P x v₀) /
        derivedPriorPartition P S v₀ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx ↦
      derivedPrior_eq_div_outputMarginalProb P S v₀ hx (hpos x hx)
  rw [hcongr, ← derivedPriorPartition_def]
  exact div_self hκ.ne'

/-- **MaxCal prior for non-deterministic networks**:
under positivity $P_V(x, v_0) > 0$ across a nonempty support $S = \mathrm{Supp}(d)$, the derived
prior $\mu_d$ has strictly positive partition constant $\kappa_d > 0$ and is a Gibbs
distribution $e^{-\beta E_d(x)} / \kappa_d$ with inverse temperature $\beta = 1$ and energy
$E_d(x) = \log P_V(x, v_0) - h_W(x; v_0)$ (see `Papers/arxiv_2605_12536/README.md`
(`## Formalization Notes`) for `5_IIT_FEP.tex:87, 201`, which write $\beta = -1$). -/
theorem derivedPrior_eq_gibbs [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hpos : ∀ x ∈ S, 0 < outputMarginalProb P x v₀) {x : X} (hx : x ∈ S) :
    0 < derivedPriorPartition P S v₀ ∧
      derivedPrior P S v₀ x =
        Real.exp (-((1 : ℝ) * derivedPriorEnergy P v₀ x)) / derivedPriorPartition P S v₀ ∧
      derivedPrior P S v₀ x =
        Real.exp (-derivedPriorEnergy P v₀ x) / derivedPriorPartition P S v₀ := by
  have hκ := derivedPriorPartition_pos P hS hpos
  refine ⟨hκ, ?_, ?_⟩
  · simp only [derivedPrior_apply, hx, ↓reduceIte, derivedPriorEnergy_def, one_mul]
    congr 2; ring
  · simp only [derivedPrior_apply, hx, ↓reduceIte, derivedPriorEnergy_def]
    congr 2; ring

/-- **Bayes' theorem for the derived MaxCal prior** (Section 5.1.3, Eq. 5.6 & `\label{MaxCalThm}`):
updating $\mu_d(x)$ by the observation likelihood $P_V(x, v_0)$ recovers the output-constrained
MaxCal posterior $\mu_{c'}(x \mid v_0)$. -/
theorem derivedPrior_bayes_posterior [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hpos : ∀ x ∈ S, 0 < outputMarginalProb P x v₀) (x : X) :
    (derivedPrior P S v₀ x * outputMarginalProb P x v₀) /
      (∑ x' ∈ S, derivedPrior P S v₀ x' * outputMarginalProb P x' v₀) =
      constrainedOutputPosterior P S v₀ x := by
  have hκ := derivedPriorPartition_pos P hS hpos
  have hterm : ∀ x' ∈ S,
      derivedPrior P S v₀ x' * outputMarginalProb P x' v₀ =
        Real.exp (condOutputEntropy P v₀ x') / derivedPriorPartition P S v₀ := fun x' hx' ↦ by
    rw [derivedPrior_eq_div_outputMarginalProb P S v₀ hx' (hpos x' hx'), div_right_comm,
      div_mul_cancel₀ _ (hpos x' hx').ne']
  have hdenom :
      ∑ x' ∈ S, derivedPrior P S v₀ x' * outputMarginalProb P x' v₀ =
        constrainedOutputPosteriorPartition P S v₀ / derivedPriorPartition P S v₀ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← constrainedOutputPosteriorPartition_def]
  rw [hdenom]
  by_cases hx : x ∈ S
  · rw [hterm x hx]
    simp only [constrainedOutputPosterior_apply, hx, ↓reduceIte,
      div_div_div_cancel_right₀ hκ.ne']
  · rw [derivedPrior_apply, constrainedOutputPosterior_apply, ite_eq_right hx, ite_eq_right hx,
      zero_mul, zero_div]

/-- When $P_V(x, v_0) = 1$ for all $x \in S$ and $\bm{P}$ is row-stochastic, $h_W(x; v_0) = h(x)$
on $S$ and $\kappa_d \le \kappa(\bm{P})$ (sharp form of `5_IIT_FEP.tex:264`; see `Errata.lean`
when $P_V < 1$). -/
theorem derivedPriorPartition_le_maxCalPartition [Fintype X] [Fintype V_out] [Fintype W_out]
    {P : Matrix X (V_out × W_out) ℝ} (hP : IsStochasticMatrix P)
    (S : Finset X) {v₀ : V_out} (hPV : ∀ x ∈ S, outputMarginalProb P x v₀ = 1) :
    derivedPriorPartition P S v₀ ≤ maxCalPartition P := by
  classical
  have hrow_eq : ∀ x ∈ S, condOutputEntropy P v₀ x = rowCondEntropy P x := fun x hx ↦ by
    have hzero : ∀ v ≠ v₀, ∀ w : W_out, P x (v, w) = 0 := fun v hv w ↦ by
      have hsum_all := hP.row_sum x
      rw [Fintype.sum_prod_type] at hsum_all
      have hsub : outputMarginalProb P x v₀ + ∑ w' : W_out, P x (v, w') ≤
          ∑ v' : V_out, ∑ w' : W_out, P x (v', w') := by
        rw [outputMarginalProb_apply]
        simpa [Finset.sum_pair hv.symm] using
          Finset.sum_le_sum_of_subset_of_nonneg (s := {v₀, v}) (t := Finset.univ)
            (Finset.subset_univ _)
            (fun v' _ _ ↦ Finset.sum_nonneg fun w' _ ↦ hP.nonneg x (v', w'))
      have hw_le : P x (v, w) ≤ ∑ w' : W_out, P x (v, w') :=
        Finset.single_le_sum (fun w' _ ↦ hP.nonneg x (v, w')) (Finset.mem_univ w)
      linarith [hPV x hx, hP.nonneg x (v, w)]
    rw [condOutputEntropy_def, rowCondEntropy_def, finiteShannonEntropy_def,
      finiteShannonEntropy_def, Fintype.sum_prod_type]
    congr 1
    rw [Fintype.sum_eq_single v₀
      (fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by simp [hzero v hv w])]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [condOutputDist_apply, hPV x hx, div_one]
  rw [derivedPriorPartition_def, maxCalPartition_def]
  have hS_eq :
      ∑ x ∈ S, Real.exp (condOutputEntropy P v₀ x) / outputMarginalProb P x v₀ =
        ∑ x ∈ S, Real.exp (rowCondEntropy P x) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hrow_eq x hx, hPV x hx, div_one]
  rw [hS_eq]
  exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ (Real.exp_pos _).le

/-- Logarithmic reserve inequality $\log \kappa_d \le \log \kappa$ whenever $S$ is nonempty and
$P_V(x, v_0) = 1$ on $S$ (sharp version of `5_IIT_FEP.tex:264`). -/
theorem log_derivedPriorPartition_le_log_maxCalPartition [Fintype X] [Fintype V_out]
    [Fintype W_out] {P : Matrix X (V_out × W_out) ℝ} (hP : IsStochasticMatrix P)
    {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hPV : ∀ x ∈ S, outputMarginalProb P x v₀ = 1) :
    Real.log (derivedPriorPartition P S v₀) ≤ Real.log (maxCalPartition P) :=
  Real.log_le_log (derivedPriorPartition_pos P hS fun x hx ↦ by rw [hPV x hx]; norm_num)
    (derivedPriorPartition_le_maxCalPartition hP S hPV)

/-- Combined input-output support $\{y_0\} \times S_Z \subseteq Y_{\mathrm{in}} \times
Z_{\mathrm{in}}$ under combined constraint $d = c \land c'$ (`5_IIT_FEP.tex:195-225`). -/
def combinedConstraintSupport [DecidableEq Y_in] [DecidableEq Z_in] (y₀ : Y_in)
    (S_Z : Finset Z_in) : Finset (Y_in × Z_in) :=
  S_Z.image fun z ↦ (y₀, z)

@[simp, grind =]
lemma mem_combinedConstraintSupport [DecidableEq Y_in] [DecidableEq Z_in] (y₀ : Y_in)
    (S_Z : Finset Z_in) (y : Y_in) (z : Z_in) :
    (y, z) ∈ combinedConstraintSupport y₀ S_Z ↔ y = y₀ ∧ z ∈ S_Z := by
  simp only [combinedConstraintSupport, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨z', hz', hy, hz⟩ ↦ ⟨hy.symm, hz ▸ hz'⟩, fun ⟨hy, hz⟩ ↦ ⟨z, hz, hy.symm, rfl⟩⟩

lemma nonempty_combinedConstraintSupport [DecidableEq Y_in] [DecidableEq Z_in] (y₀ : Y_in)
    (S_Z : Finset Z_in) :
    (combinedConstraintSupport y₀ S_Z).Nonempty ↔ S_Z.Nonempty := by
  simp [combinedConstraintSupport]

/-- Partition constant $\kappa_d$ under combined constraints $c \equiv (\bm{Y}^t = y_0)$ and
$c' \equiv (\bm{V}^{t+1} = v_0)$ coincides with the sliced partition constant over $S_Z$
(`5_IIT_FEP.tex:207-223`). -/
theorem derivedPriorPartition_combinedConstraintSupport [DecidableEq Y_in] [DecidableEq Z_in]
    [Fintype W_out] (P : Matrix (Y_in × Z_in) (V_out × W_out) ℝ) (y₀ : Y_in)
    (S_Z : Finset Z_in) (v₀ : V_out) :
    derivedPriorPartition P (combinedConstraintSupport y₀ S_Z) v₀ =
      derivedPriorPartition (inputSliceMatrix P y₀) S_Z v₀ := by
  rw [derivedPriorPartition_def, derivedPriorPartition_def, combinedConstraintSupport,
    Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).2)]
  rfl

/-- Specialization of `derivedPrior` under combined constraints $d = c \land c'$ on $\{y_0\} \times
S_Z$ (`5_IIT_FEP.tex:195-225`): on the active slice $y = y_0$, `derivedPrior` equals the slice
derived prior on `Z_in`. -/
theorem derivedPrior_combinedConstraintSupport_apply_mem [DecidableEq Y_in] [DecidableEq Z_in]
    [Fintype W_out] (P : Matrix (Y_in × Z_in) (V_out × W_out) ℝ) (y₀ : Y_in)
    (S_Z : Finset Z_in) (v₀ : V_out) (z : Z_in) :
    derivedPrior P (combinedConstraintSupport y₀ S_Z) v₀ (y₀, z) =
      derivedPrior (inputSliceMatrix P y₀) S_Z v₀ z := by
  by_cases hz : z ∈ S_Z
  · have hmem : (y₀, z) ∈ combinedConstraintSupport y₀ S_Z :=
      (mem_combinedConstraintSupport y₀ S_Z y₀ z).mpr ⟨rfl, hz⟩
    simp only [derivedPrior_apply, hmem, hz, ↓reduceIte,
      derivedPriorPartition_combinedConstraintSupport]
    rfl
  · have hnmem : (y₀, z) ∉ combinedConstraintSupport y₀ S_Z := fun h ↦
      hz ((mem_combinedConstraintSupport y₀ S_Z y₀ z).mp h).2
    rw [derivedPrior_apply, derivedPrior_apply, ite_eq_right hnmem, ite_eq_right hz]

/-- Off the constrained slice $y \ne y_0$, the combined-constraint `derivedPrior` vanishes. -/
theorem derivedPrior_combinedConstraintSupport_apply_ne [DecidableEq Y_in] [DecidableEq Z_in]
    [Fintype W_out] (P : Matrix (Y_in × Z_in) (V_out × W_out) ℝ) (y₀ : Y_in)
    (S_Z : Finset Z_in) (v₀ : V_out) {y : Y_in} (hy : y ≠ y₀) (z : Z_in) :
    derivedPrior P (combinedConstraintSupport y₀ S_Z) v₀ (y, z) = 0 := by
  have hnmem : (y, z) ∉ combinedConstraintSupport y₀ S_Z := fun h ↦
    hy ((mem_combinedConstraintSupport y₀ S_Z y z).mp h).1
  rw [derivedPrior_apply, ite_eq_right hnmem]

/-- When the output constraint is vacuous (`V_out = Unit`), the combined-constraint `derivedPrior`
on $\{y_0\} \times Z_{\mathrm{in}}$ reduces identically to `constrainedInputMaxCal P y₀`
($\delta_{y_0} \otimes \hat{\mu}_c$, `5_IIT_FEP.tex:130-225`). -/
theorem derivedPrior_combinedConstraintSupport_unit_eq_constrainedInputMaxCal
    [DecidableEq Y_in] [DecidableEq Z_in] [Fintype Z_in] [Fintype W_out]
    {P : Matrix (Y_in × Z_in) (Unit × W_out) ℝ} (hP : IsStochasticMatrix P) (y₀ : Y_in) :
    derivedPrior P (combinedConstraintSupport y₀ Finset.univ) () =
      constrainedInputMaxCal P y₀ := by
  have hPV : ∀ (y : Y_in) (z : Z_in), outputMarginalProb P (y, z) () = 1 := fun y z ↦ by
    rw [outputMarginalProb_apply, ← hP.row_sum (y, z), Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit)]
  have hhW : ∀ (y : Y_in) (z : Z_in),
      condOutputEntropy P () (y, z) = rowCondEntropy P (y, z) := fun y z ↦ by
    rw [condOutputEntropy_def, rowCondEntropy_def, finiteShannonEntropy_def,
      finiteShannonEntropy_def, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [condOutputDist_apply, hPV y z, div_one]
  have hpart : derivedPriorPartition P (combinedConstraintSupport y₀ Finset.univ) () =
      constrainedInputPartition P y₀ := by
    rw [derivedPriorPartition_combinedConstraintSupport, derivedPriorPartition_def,
      constrainedInputPartition_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hPV' : outputMarginalProb (inputSliceMatrix P y₀) z () = 1 := hPV y₀ z
    have hhW' : condOutputEntropy (inputSliceMatrix P y₀) () z = rowCondEntropy P (y₀, z) :=
      hhW y₀ z
    rw [hhW', hPV', div_one]
  ext ⟨y, z⟩
  by_cases hy : y = y₀
  · subst hy
    have hmem : (y, z) ∈ combinedConstraintSupport y Finset.univ :=
      (mem_combinedConstraintSupport y Finset.univ y z).mpr ⟨rfl, Finset.mem_univ z⟩
    simp only [derivedPrior_apply, hmem, ↓reduceIte, constrainedInputMaxCal_apply,
      constrainedInputMarginal_apply, hPV y z, Real.log_one, sub_zero, hhW y z, hpart]
  · rw [derivedPrior_combinedConstraintSupport_apply_ne P y₀ Finset.univ () hy z]
    simp only [constrainedInputMaxCal_apply, hy, ↓reduceIte]

/-- Cross-entropy identity underlying Corollary 5.1: whenever row $x$ of
$\bm{P}$ is nonnegative and $P_V(x, v_0) > 0$,
$\mathcal{H}(P_d(x, \cdot), P(x, \cdot)) = h_W(x; v_0) - \log P_V(x, v_0)$. -/
theorem finiteCrossEntropy_fullCondOutputDist [DecidableEq V_out] [Fintype V_out] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) {x : X}
    (hnn : ∀ y, 0 ≤ P x y) (hPV : 0 < outputMarginalProb P x v₀) :
    finiteCrossEntropy (fullCondOutputDist P v₀ x) (P x) =
      condOutputEntropy P v₀ x - Real.log (outputMarginalProb P x v₀) := by
  rw [finiteCrossEntropy_def, condOutputEntropy_def, finiteShannonEntropy_def,
    Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single v₀ (fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by
    rw [fullCondOutputDist_apply, ite_eq_right hv, zero_mul])]
  simp_rw [fullCondOutputDist_apply, ite_true]
  have hsum_w : ∑ w : W_out, condOutputDist P v₀ x w = 1 := by
    simp_rw [condOutputDist_apply, ← Finset.sum_div]
    exact div_self hPV.ne'
  have hterm : ∀ w : W_out,
      condOutputDist P v₀ x w * Real.log (P x (v₀, w)) =
        condOutputDist P v₀ x w * Real.log (condOutputDist P v₀ x w) +
          condOutputDist P v₀ x w * Real.log (outputMarginalProb P x v₀) := fun w ↦ by
    by_cases hP : P x (v₀, w) = 0
    · simp [condOutputDist_apply, hP]
    · have hPpos : 0 < P x (v₀, w) := lt_of_le_of_ne (hnn (v₀, w)) (Ne.symm hP)
      rw [condOutputDist_apply, Real.log_div hPpos.ne' hPV.ne']; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w, one_mul]
  ring

/-- Product representation of $\mathrm{Perp}(P_d(x, \cdot), P(x, \cdot))$: whenever row $x$ of
$\bm{P}$ is nonnegative and $P_V(x, v_0) > 0$,
$\mathrm{Perp}(P_d(x, \cdot), P(x, \cdot)) =
\prod_{y \in V_{\mathrm{out}} \times W_{\mathrm{out}}} \frac{1}{\bm{P}(x, y)^{P_d(x, y)}}$. -/
theorem crossPerplexity_fullCondOutputDist_eq_prod [DecidableEq V_out] [Fintype V_out]
    [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ) (v₀ : V_out) {x : X}
    (hnn : ∀ y, 0 ≤ P x y) (hPV : 0 < outputMarginalProb P x v₀) :
    crossPerplexity (fullCondOutputDist P v₀ x) (P x) =
      ∏ y : V_out × W_out, 1 / (P x y) ^ (fullCondOutputDist P v₀ x y) := by
  rw [crossPerplexity_def, finiteCrossEntropy_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun ⟨v, w⟩ _ ↦ ?_
  by_cases hPxy : P x (v, w) = 0
  · have hPd : fullCondOutputDist P v₀ x (v, w) = 0 := by
      rw [fullCondOutputDist_apply]
      split_ifs with hv
      · subst hv; simp [condOutputDist_apply, hPxy]
      · rfl
    simp [hPxy, hPd]
  · have hpos : 0 < P x (v, w) := lt_of_le_of_ne (hnn (v, w)) (Ne.symm hPxy)
    rw [Real.rpow_def_of_pos hpos, one_div, ← Real.exp_neg]
    congr 1
    ring

/-- **Derived priors in perplexity terms** (Corollary 5.1):
for every $x \in S = \mathrm{Supp}(d)$ when $\bm{P}$ is nonnegative across $S$ and
$P_V(x', v_0) > 0$ for all $x' \in S$, we have $\kappa_d > 0$ and
$$\mu_d(x) = \frac{\mathrm{Perp}(P_d(x, \cdot), P(x, \cdot))}{\kappa_d} =
\frac{1}{\kappa_d} \prod_{y \in V_{\mathrm{out}} \times W_{\mathrm{out}}}
\left(\frac{1}{\bm{P}(x, y)^{P_d(x, y)}}\right).$$ -/
theorem derivedPrior_eq_crossPerplexity_div [DecidableEq X] [DecidableEq V_out]
    [Fintype V_out] [Fintype W_out] (P : Matrix X (V_out × W_out) ℝ)
    {S : Finset X} (v₀ : V_out) {x : X} (hx : x ∈ S)
    (hS_nn : ∀ x' ∈ S, ∀ y, 0 ≤ P x' y)
    (hpos : ∀ x' ∈ S, 0 < outputMarginalProb P x' v₀) :
    0 < derivedPriorPartition P S v₀ ∧
    derivedPrior P S v₀ x =
      crossPerplexity (fullCondOutputDist P v₀ x) (P x) / derivedPriorPartition P S v₀ ∧
    derivedPrior P S v₀ x =
      (1 / derivedPriorPartition P S v₀) *
        ∏ y : V_out × W_out, 1 / (P x y) ^ (fullCondOutputDist P v₀ x y) := by
  have hκ := derivedPriorPartition_pos P ⟨x, hx⟩ hpos
  have hPV := hpos x hx
  have hce := finiteCrossEntropy_fullCondOutputDist P v₀ (hS_nn x hx) hPV
  have h1 : derivedPrior P S v₀ x =
      crossPerplexity (fullCondOutputDist P v₀ x) (P x) / derivedPriorPartition P S v₀ := by
    simp only [derivedPrior_apply, hx, ↓reduceIte, ← hce, crossPerplexity_def]
  refine ⟨hκ, h1, ?_⟩
  rw [h1, crossPerplexity_fullCondOutputDist_eq_prod P v₀ (hS_nn x hx) hPV, one_div_mul_eq_div]

end ConstrainedMaxCal

end Papers.arxiv_2605_12536

end
