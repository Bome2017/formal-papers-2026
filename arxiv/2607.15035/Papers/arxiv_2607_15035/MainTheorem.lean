module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
   "A Correlation-Gap Bound for Nonlinear Gaussian PCA",
   arXiv:2607.15035 (v1), https://arxiv.org/abs/2607.15035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Submodular.CorrelationGap.UniformMatroidAsymptotics
public import Papers.arxiv_2607_15035.Defs
public import Papers.arxiv_2607_15035.LayerCake
public import Papers.arxiv_2607_15035.LowRank
public import Papers.arxiv_2607_15035.ThresholdRelaxation

/-!
# Main Correlation-Gap Bound, Constant Asymptotics, and Non-Vacuity Witnesses

This module formalizes Section 3.3 (, lines 724--772), the constant
monotonicity and convergence behavior illustrated in Figure 1
(, lines 774--785), and the complete statement of Theorem 2
(, lines 349--387) of *A Correlation-Gap Bound for Nonlinear Gaussian PCA*
(`arXiv:2607.15035v1`), together with concrete non-degenerate intended-domain witnesses for both
the high-rank ($r > d$) and low-rank ($r \le d$) branches.

## Main declarations

* `Papers.arxiv_2607_15035.correlationGapConst_antitone_right`,
  `Papers.arxiv_2607_15035.inv_correlationGapConst_mono_right`,
  `Papers.arxiv_2607_15035.tendsto_correlationGapConst_atTop`: monotonicity of $c_{d, r}$
  and $c_{d, r}^{-1}$ in $r > d$ and convergence $c_{d, r} \to \gamma_d$ as $r \to \infty$.
* `Papers.arxiv_2607_15035.inv_limitingCorrelationGapConst_asymptotics_second_order`,
  `Papers.arxiv_2607_15035.inv_limitingCorrelationGapConst_asymptotics_first_order`: Stirling
  asymptotic expansions $\gamma_d^{-1} = 1 + (2\pi d)^{-1/2} + O(d^{-1}) = 1 + O(d^{-1/2})$.
* `Papers.arxiv_2607_15035.correlation_gap_bound_of_lt_rank`,
  `Papers.arxiv_2607_15035.retainedEnergy_le_inv_correlationGapConst_mul_klRetainedEnergy`,
`Papers.arxiv_2607_15035.retainedEnergy_le_inv_limitingCorrelationGapConst_mul_klRetainedEnergy`,
  `Papers.arxiv_2607_15035.integral_topEnergy_sqProjVec_le_of_hasLaw`,
  `Papers.arxiv_2607_15035.main_theorem`: Theorem 2 and its basis-level
  and random-vector (`HasLaw`) forms.
* `Papers.arxiv_2607_15035.exampleCovMatrix`,
  `Papers.arxiv_2607_15035.exampleCovMatrix_witness`,
  `Papers.arxiv_2607_15035.exampleLowRankCovMatrix`,
  `Papers.arxiv_2607_15035.exampleLowRankCovMatrix_witness`: non-degenerate intended-domain
  witnesses in $\mathbb{R}^3$ for both branches of Theorem 2.

## Source correspondence

* `main.tex` lines 222--229, 349--387, 724--785: Theorem 2, Section 3.3, and
  Figure 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15035

open PaperLib
open MeasureTheory Matrix Finset Function Filter Real Topology Asymptotics
open ProbabilityTheory Optimization
open scoped BigOperators RealInnerProductSpace NNReal MatrixOrder

/-! ### Monotonicity, convergence, and Stirling asymptotics for $c_{d, r}$ and $\gamma_d$ -/

/-- For fixed $d \ge 1$, the finite-rank correlation-gap constant $r \mapsto c_{d, r}$ is
antitone on $\{r : d < r\}$. -/
theorem correlationGapConst_antitone_right {d r₁ r₂ : ℕ} (hd : 1 ≤ d) (hdr₁ : d < r₁)
    (h₁₂ : r₁ ≤ r₂) : correlationGapConst d r₂ ≤ correlationGapConst d r₁ := by
  induction h₁₂ with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (correlationGapConst_ge_succ hd (hdr₁.trans_le hm)).trans ih

/-- For fixed $d \ge 1$, the reciprocal correlation-gap factor $r \mapsto c_{d, r}^{-1}$ is
monotone nondecreasing on $\{r : d < r\}$. -/
theorem inv_correlationGapConst_mono_right {d r₁ r₂ : ℕ} (hd : 1 ≤ d) (hdr₁ : d < r₁)
    (h₁₂ : r₁ ≤ r₂) : (correlationGapConst d r₁)⁻¹ ≤ (correlationGapConst d r₂)⁻¹ :=
  inv_anti₀ (correlationGapConst_pos hd (hdr₁.trans_le h₁₂))
    (correlationGapConst_antitone_right hd hdr₁ h₁₂)

/-- For fixed $d \ge 1$, $c_{d, r} \to \gamma_d$ as $r \to \infty$. -/
theorem tendsto_correlationGapConst_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℕ ↦ correlationGapConst d r) atTop (𝓝 (limitingCorrelationGapConst d)) :=
  tendsto_correlationGapConst hd

/-- Second-order Stirling asymptotic expansion of $\gamma_d^{-1}$:
$\gamma_d^{-1} = 1 + \frac{1}{\sqrt{2\pi d}} + O(d^{-1})$. -/
theorem inv_limitingCorrelationGapConst_asymptotics_second_order :
    (fun k : ℕ ↦
      (limitingCorrelationGapConst k)⁻¹ - (1 + 1 / √(2 * Real.pi * (k : ℝ)))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
  isBigO_inv_limitingCorrelationGapConst_sub_one_add

/-- First-order Stirling asymptotic expansion of $\gamma_d^{-1}$:
$\gamma_d^{-1} = 1 + O(d^{-1/2})$. -/
theorem inv_limitingCorrelationGapConst_asymptotics_first_order :
    (fun k : ℕ ↦ (limitingCorrelationGapConst k)⁻¹ - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
  isBigO_inv_limitingCorrelationGapConst_sub_one

/-! ### Theorem 2: Correlation-gap bound for nonlinear Gaussian PCA -/

/-- For $\lambda \in \mathbb{R}_+^p$, `klRetainedEnergyVec d lam` is nonnegative. -/
theorem klRetainedEnergyVec_nonneg {p : ℕ} (d : ℕ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ klRetainedEnergyVec d lam := by
  rw [klRetainedEnergyVec_def]
  exact integral_nonneg fun z ↦ topEnergy_nonneg d fun i ↦ mul_nonneg (hlam i) (sq_nonneg _)

/-- For $\Sigma \succeq 0$, $\mathrm{KL}_d(\Sigma) \ge 0$. -/
theorem klRetainedEnergy_nonneg {p : ℕ} (d : ℕ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : 0 ≤ klRetainedEnergy d S := by
  rw [klRetainedEnergy_def]
  exact klRetainedEnergyVec_nonneg d (sortedEigenvalues_nonneg hS)

/-- **Theorem 2, high-rank inequality chain ($r > d$)**: for $d \ge 1$ and $\Sigma \succeq 0$
with $r = \mathrm{rank}(\Sigma) > d$ (which automatically gives $d < p$),
$$\mathrm{KL}_d(\Sigma) \le \mathrm{OPT}_d(\Sigma) \le c_{d, r}^{-1}\,\mathrm{KL}_d(\Sigma) \le
  \gamma_d^{-1}\,\mathrm{KL}_d(\Sigma).$$ -/
theorem correlation_gap_bound_of_lt_rank {p d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdr : d < S.rank) :
    klRetainedEnergy d S ≤ optRetainedEnergy d S ∧
      optRetainedEnergy d S ≤ (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S ∧
      (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S ≤
        (limitingCorrelationGapConst d)⁻¹ * klRetainedEnergy d S :=
  ⟨klRetainedEnergy_le_optRetainedEnergy d hS,
    (optRetainedEnergy_le_thresholdRelaxation d hS).trans
      (thresholdRelaxation_le_inv_correlationGapConst_mul_klRetainedEnergy hd hS hdr),
    mul_le_mul_of_nonneg_right
      (inv_correlationGapConst_le_inv_limitingCorrelationGapConst hd hdr)
      (klRetainedEnergy_nonneg d hS)⟩

/-- **Finite-rank correlation-gap bound for every orthonormal basis $V \in O(p)$**: for $d \ge 1$,
$\Sigma \succeq 0$ with $r = \mathrm{rank}(\Sigma) > d$, and $V \in O(p)$,
$\mathcal{R}_d(V; \Sigma) \le c_{d, r}^{-1}\,\mathrm{KL}_d(\Sigma)$. -/
theorem retainedEnergy_le_inv_correlationGapConst_mul_klRetainedEnergy {p d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdr : d < S.rank)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    retainedEnergy d V S ≤ (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S :=
  (retainedEnergy_le_optRetainedEnergy d hV hS).trans
    (correlation_gap_bound_of_lt_rank hd hS hdr).2.1

/-- **Dimension-free correlation-gap bound for every orthonormal basis $V \in O(p)$**: for every
$d \ge 1$, $\Sigma \succeq 0$ (of arbitrary rank), and $V \in O(p)$,
$\mathcal{R}_d(V; \Sigma) \le \gamma_d^{-1}\,\mathrm{KL}_d(\Sigma)$. -/
theorem retainedEnergy_le_inv_limitingCorrelationGapConst_mul_klRetainedEnergy {p d : ℕ}
    (hd : 1 ≤ d) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    retainedEnergy d V S ≤ (limitingCorrelationGapConst d)⁻¹ * klRetainedEnergy d S := by
  rcases le_or_gt S.rank d with hr | hdr
  · have h1 : 1 ≤ (limitingCorrelationGapConst d)⁻¹ :=
      (one_le_inv₀ (limitingCorrelationGapConst_pos hd)).2
        (limitingCorrelationGapConst_lt_one d).le
    calc retainedEnergy d V S
        ≤ optRetainedEnergy d S := retainedEnergy_le_optRetainedEnergy d hV hS
      _ = 1 * klRetainedEnergy d S := by
          rw [optRetainedEnergy_eq_klRetainedEnergy_of_rank_le hS hr, one_mul]
      _ ≤ (limitingCorrelationGapConst d)⁻¹ * klRetainedEnergy d S :=
          mul_le_mul_of_nonneg_right h1 (klRetainedEnergy_nonneg d hS)
  · exact (retainedEnergy_le_inv_correlationGapConst_mul_klRetainedEnergy hd hS hdr hV).trans
      (correlation_gap_bound_of_lt_rank hd hS hdr).2.2

/-- **Random-vector (`HasLaw`) form of the dimension-free correlation-gap bound**: for any random
vector $g \sim N(0, \Sigma)$ in $\mathbb{R}^p$ with $\Sigma \succeq 0$, any $d \ge 1$, and any
orthonormal basis $V \in O(p)$,
$\mathbb{E}[\mathrm{Top}_d((v_1^\top g)^2, \ldots, (v_p^\top g)^2)] \le
\gamma_d^{-1}\,\mathrm{KL}_d(\Sigma)$. -/
theorem integral_topEnergy_sqProjVec_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {g : Ω → EuclideanSpace ℝ (Fin p)} (hg : HasLaw g (multivariateGaussian 0 S) P)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (∫ ω, topEnergy d (sqProjVec V (g ω)) ∂P) ≤
      (limitingCorrelationGapConst d)⁻¹ * klRetainedEnergy d S := by
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ topEnergy d (sqProjVec V x)) :=
    (continuous_topEnergy d).comp (continuous_sqProjVec V)
  have hEq : (∫ ω, topEnergy d (sqProjVec V (g ω)) ∂P) = retainedEnergy d V S := by
    rw [retainedEnergy_def, ← hg.map_eq,
      integral_map hg.aemeasurable hf_cont.aestronglyMeasurable]
  rw [hEq]
  exact retainedEnergy_le_inv_limitingCorrelationGapConst_mul_klRetainedEnergy hd hS hV

/-- **Theorem 2 (Correlation-gap bound for nonlinear Gaussian PCA)**:
let $d \ge 1$ and $\Sigma \succeq 0$ in $\mathbb{R}^{p \times p}$ with rank
$r = \mathrm{rank}(\Sigma)$ (generalizing the paper's $1 \le d \le p$ setting to all $d \ge 1$,
as $\mathrm{Top}_d$ equals the full coordinate sum when $d \ge p$ and $r > d$ entails $d < p$).
1. If $r \le d$, then $\mathrm{OPT}_d(\Sigma) = \mathrm{KL}_d(\Sigma) = \mathrm{Tr}(\Sigma)$.
2. If $r > d$, then
   $\mathrm{KL}_d(\Sigma) \le \mathrm{OPT}_d(\Sigma) \le c_{d, r}^{-1}\,\mathrm{KL}_d(\Sigma) \le
   \gamma_d^{-1}\,\mathrm{KL}_d(\Sigma)$.
3. As $k \to \infty$,
   $\gamma_k^{-1} = 1 + \frac{1}{\sqrt{2\pi k}} + O(k^{-1}) = 1 + O(k^{-1/2})$. -/
theorem main_theorem {p d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (S.rank ≤ d →
      optRetainedEnergy d S = klRetainedEnergy d S ∧ klRetainedEnergy d S = S.trace) ∧
    (d < S.rank →
      klRetainedEnergy d S ≤ optRetainedEnergy d S ∧
        optRetainedEnergy d S ≤ (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S ∧
        (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S ≤
          (limitingCorrelationGapConst d)⁻¹ * klRetainedEnergy d S) ∧
    ((fun k : ℕ ↦
      (limitingCorrelationGapConst k)⁻¹ - (1 + 1 / √(2 * Real.pi * (k : ℝ)))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
    ((fun k : ℕ ↦ (limitingCorrelationGapConst k)⁻¹ - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  ⟨fun hr ↦ ⟨optRetainedEnergy_eq_klRetainedEnergy_of_rank_le hS hr,
      klRetainedEnergy_eq_trace_of_rank_le hS hr⟩,
    correlation_gap_bound_of_lt_rank hd hS,
    isBigO_inv_limitingCorrelationGapConst_sub_one_add,
    isBigO_inv_limitingCorrelationGapConst_sub_one⟩

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- For $d \ge 1$ and $\lambda \in \mathbb{R}_+^p$, every individual variance $\lambda_i$ is
bounded above by the Karhunen--Loève retained energy $\mathrm{KL}_d(\lambda)$. -/
theorem apply_le_klRetainedEnergyVec {p d : ℕ} (hd : 1 ≤ d) {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i : Fin p) :
    lam i ≤ klRetainedEnergyVec d lam := by
  have hint_top : Integrable (fun z : Fin p → ℝ ↦ topEnergy d (fun j ↦ lam j * z j ^ 2))
      (Analysis.stdGaussianPiMeasure p) := by
    refine (integrable_sum_mul_sq_stdGaussianPiMeasure lam).mono'
      (((continuous_topEnergy d).comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have hnn : ∀ j : Fin p, 0 ≤ lam j * z j ^ 2 := fun j ↦ mul_nonneg (hlam j) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (topEnergy_nonneg d hnn)]
    exact topEnergy_le_sum d hnn
  have hlhs : lam i = ∫ z : Fin p → ℝ, (lam i * z i ^ 2) ∂Analysis.stdGaussianPiMeasure p := by
    rw [integral_const_mul, integral_sq_eval_stdGaussianPiMeasure, mul_one]
  rw [hlhs, klRetainedEnergyVec_def]
  refine integral_mono ((integrable_sq_eval_stdGaussianPiMeasure p i).const_mul (lam i)) hint_top
    fun z ↦ ?_
  dsimp only
  have hnn : ∀ j : Fin p, 0 ≤ lam j * z j ^ 2 := fun j ↦ mul_nonneg (hlam j) (sq_nonneg _)
  have h1 : lam i * z i ^ 2 ≤ topEnergy 1 (fun j ↦ lam j * z j ^ 2) := by
    simpa using sum_finset_le_topEnergy (fun j ↦ lam j * z j ^ 2) {i} (card_singleton i)
  exact h1.trans (topEnergy_mono_left hd hnn)

/-- For $d \ge 1$ and $\Sigma \succeq 0$ of positive rank $\mathrm{rank}(\Sigma) > 0$, the
Karhunen--Loève retained energy is strictly positive: $0 < \mathrm{KL}_d(\Sigma)$. -/
theorem klRetainedEnergy_pos_of_rank_pos {p d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hr : 0 < S.rank) :
    0 < klRetainedEnergy d S := by
  have hrp : S.rank ≤ p := by
    rw [rank_eq_card_pos_sortedEigenvalues hS]
    exact (card_le_univ _).trans_eq (Fintype.card_fin p)
  set i₀ : Fin p := ⟨0, hr.trans_le hrp⟩
  have hi₀_pos : 0 < sortedEigenvalues S i₀ :=
    (sortedEigenvalues_pos_iff_val_lt_rank hS i₀).2 hr
  rw [klRetainedEnergy_def]
  exact hi₀_pos.trans_le (apply_le_klRetainedEnergyVec hd (sortedEigenvalues_nonneg hS) i₀)

/-- Concrete non-isotropic positive-definite diagonal covariance matrix
$\Sigma = \mathrm{diag}(3, 2, 1)$ on $\mathbb{R}^3$. -/
def exampleCovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![3, 2, 1]

/-- `exampleCovMatrix` is positive semidefinite. -/
theorem posSemidef_exampleCovMatrix : exampleCovMatrix.PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `exampleCovMatrix` has full rank $3$. -/
theorem rank_exampleCovMatrix : exampleCovMatrix.rank = 3 := by
  have hdet : IsUnit exampleCovMatrix.det := by
    rw [exampleCovMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  have hunit : IsUnit exampleCovMatrix := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  simpa using Matrix.rank_of_isUnit exampleCovMatrix hunit

/-- **Concrete intended-domain witness for the high-rank branch of Theorem 2**: on $\mathbb{R}^3$
with $\Sigma = \mathrm{diag}(3, 2, 1)$ and $d = 1$, all hypotheses of the $r > d$ branch hold
jointly with $1 < \mathrm{rank}(\Sigma) = 3$, $0 < \mathrm{KL}_1(\Sigma)$, and the full
correlation-gap inequality chain. -/
theorem exampleCovMatrix_witness :
    exampleCovMatrix.PosSemidef ∧
      1 < exampleCovMatrix.rank ∧
      0 < klRetainedEnergy 1 exampleCovMatrix ∧
      klRetainedEnergy 1 exampleCovMatrix ≤ optRetainedEnergy 1 exampleCovMatrix ∧
      optRetainedEnergy 1 exampleCovMatrix ≤
        (correlationGapConst 1 exampleCovMatrix.rank)⁻¹ * klRetainedEnergy 1 exampleCovMatrix ∧
      (correlationGapConst 1 exampleCovMatrix.rank)⁻¹ * klRetainedEnergy 1 exampleCovMatrix ≤
        (limitingCorrelationGapConst 1)⁻¹ * klRetainedEnergy 1 exampleCovMatrix := by
  have hS := posSemidef_exampleCovMatrix
  have hdr : 1 < exampleCovMatrix.rank := by rw [rank_exampleCovMatrix]; decide
  have hpos : 0 < klRetainedEnergy 1 exampleCovMatrix :=
    klRetainedEnergy_pos_of_rank_pos le_rfl hS (by omega)
  obtain ⟨h1, h2, h3⟩ := correlation_gap_bound_of_lt_rank le_rfl hS hdr
  exact ⟨hS, hdr, hpos, h1, h2, h3⟩

/-- Concrete rank-deficient positive-semidefinite covariance matrix
$\Sigma = \mathrm{diag}(2, 0, 0)$ on $\mathbb{R}^3$. -/
def exampleLowRankCovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, 0, 0]

/-- `exampleLowRankCovMatrix` is positive semidefinite. -/
theorem posSemidef_exampleLowRankCovMatrix : exampleLowRankCovMatrix.PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `exampleLowRankCovMatrix` has rank $1$. -/
theorem rank_exampleLowRankCovMatrix : exampleLowRankCovMatrix.rank = 1 := by
  classical
  rw [exampleLowRankCovMatrix, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  ext
  fin_cases i
  · rfl
  · simp at hi
  · simp at hi

/-- **Concrete intended-domain witness for the low-rank branch of Theorem 2**: on $\mathbb{R}^3$
with $\Sigma = \mathrm{diag}(2, 0, 0)$ ($r = 1 \le d = 2$), all hypotheses of the $r \le d$ branch
hold jointly with $0 < \mathrm{KL}_2(\Sigma)$ and
$\mathrm{OPT}_2(\Sigma) = \mathrm{KL}_2(\Sigma) = \mathrm{Tr}(\Sigma) = 2$. -/
theorem exampleLowRankCovMatrix_witness :
    exampleLowRankCovMatrix.PosSemidef ∧
      exampleLowRankCovMatrix.rank ≤ 2 ∧
      0 < klRetainedEnergy 2 exampleLowRankCovMatrix ∧
      optRetainedEnergy 2 exampleLowRankCovMatrix = klRetainedEnergy 2 exampleLowRankCovMatrix ∧
      klRetainedEnergy 2 exampleLowRankCovMatrix = exampleLowRankCovMatrix.trace ∧
      exampleLowRankCovMatrix.trace = 2 := by
  have hS := posSemidef_exampleLowRankCovMatrix
  have hr1 : exampleLowRankCovMatrix.rank = 1 := rank_exampleLowRankCovMatrix
  have hr : exampleLowRankCovMatrix.rank ≤ 2 := by omega
  have hpos : 0 < klRetainedEnergy 2 exampleLowRankCovMatrix :=
    klRetainedEnergy_pos_of_rank_pos (by decide) hS (by omega)
  have hmain := (main_theorem (d := 2) (by decide) hS).1 hr
  have htr : exampleLowRankCovMatrix.trace = 2 := by
    simp [exampleLowRankCovMatrix, Matrix.trace_diagonal, Fin.sum_univ_three]
  exact ⟨hS, hr, hpos, hmain.1, hmain.2, htr⟩

end Papers.arxiv_2607_15035

end
