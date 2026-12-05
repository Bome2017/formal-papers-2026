module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02443.DeterministicContractive

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Averaged and Metrically Subregular Deterministic Timescale Separation

This module formalizes the averaged and metrically subregular reduced-system framework and
coupled convergence theorem of Carnevale, Bastianello, Schenato, Notarstefano, and Carli
(`arXiv:2608.02443`), proved under standard Lean axioms. Unlike the contractive reduced-system
regime, the reduced equilibrium set $X_{\mathrm{fix}} = \{x \in X \mid \mathcal{R}(x) = 0\}$ is
permitted to be an arbitrary nonempty closed subset of $X$ (such as a subspace or convex solution
manifold), and linear point-to-set convergence is recovered by combining $\alpha$-averagedness of
$x \mapsto x + \mathcal{R}(x)$ with $\mu$-metric subregularity.

## Main declarations

- `Papers.arxiv_2608_02443.norm_sub_smul_add_smul_sq`: Hilbert-space affine-combination
  norm-square identity
  $\|(1 - \alpha) a + \alpha b\|^2 = (1 - \alpha) \|a\|^2 + \alpha \|b\|^2 -
  \alpha (1 - \alpha) \|a - b\|^2$.
- `Papers.arxiv_2608_02443.averagedAuxOp`,
  `Papers.arxiv_2608_02443.add_reduced_eq_convex_comb`,
  `Papers.arxiv_2608_02443.averagedAuxOp_eq_self_of_mem_reducedFixedSet`: auxiliary operator
  $\mathcal{G}(x) = x + \frac{1}{\alpha} \mathcal{R}(x)$, convex decomposition
  $x + \mathcal{R}(x) = (1 - \alpha) x + \alpha \mathcal{G}(x)$, and fixed-point invariance on
  $X_{\mathrm{fix}}$.
- `Papers.arxiv_2608_02443.ReducedAveragedSubregular`,
  `Papers.arxiv_2608_02443.ReducedAveragedSubregular.exists_dist_eq_infDist`,
  `Papers.arxiv_2608_02443.isClosed_reducedFixedSet_of_lipschitz`,
  `Papers.arxiv_2608_02443.not_reducedContractive_of_nontrivial_reducedFixedSet`: averaged and
  metrically subregular reduced-system hypothesis on $X$, projection attainment onto
  $X_{\mathrm{fix}}$, automatic closedness of $X_{\mathrm{fix}}$ under Lipschitz continuity, and
  incompatibility with strict contractivity whenever $X_{\mathrm{fix}}$ has distinct equilibria.
- `Papers.arxiv_2608_02443.averagedContractionMargin`,
  `Papers.arxiv_2608_02443.averagedContractionMargin_mem_Ioc`,
  `Papers.arxiv_2608_02443.averagedContractionMargin_mem_Ioo`,
  `Papers.arxiv_2608_02443.dist_add_reduced_sq_le`,
  `Papers.arxiv_2608_02443.dist_add_reduced_le_of_averaged_subregular`,
  `Papers.arxiv_2608_02443.infDist_add_reduced_le`,
  `Papers.arxiv_2608_02443.infDist_reducedTrajectory_le`: contraction margin
  $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$, quadratic residual decrease, and linear
  contraction of $x \mapsto x + \mathcal{R}(x)$ toward closest points in $X_{\mathrm{fix}}$.
- `Papers.arxiv_2608_02443.infDist_slow_step_reducedFixedSet_le`,
  `Papers.arxiv_2608_02443.infDist_fast_step_averaged_le`,
  `Papers.arxiv_2608_02443.averaged_error_step_le_comparisonMatrix`,
  `Papers.arxiv_2608_02443.averaged_timescale_separation`,
  `Papers.arxiv_2608_02443.averaged_timescale_separation_tendsto`,
  `Papers.arxiv_2608_02443.averaged_timescale_separation_euclidean`: one-step coupled point-to-set
  error inequalities, $2 \times 2$ comparison-matrix evolution, and uniform linear convergence for
  $\delta \in (0, \min\{\bar{\delta}, 1\})$.
- `Papers.arxiv_2608_02443.exists_witness_averaged_not_contractive`: non-degenerate coupled
  $\mathbb{R}^2 \times \mathbb{R}^2$ system equipped with an anisotropic slow inner-product norm,
  proper closed unbounded invariant sets, a non-singleton $1$-dimensional fast fixed-point manifold,
  and a non-singleton slow equilibrium set refuting `ReducedContractive` while satisfying all
  hypotheses of `averaged_timescale_separation`.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`:
- , ,
  , : `ReducedAveragedSubregular`,
  `reducedAveragedSubregular_iff`, `ReducedAveragedSubregular.dist_averagedAuxOp_le`,
  `ReducedAveragedSubregular.exists_dist_eq_infDist`,
  `isClosed_reducedFixedSet_of_lipschitz`,
  `not_reducedContractive_of_nontrivial_reducedFixedSet`.
- , ,
  , : `norm_sub_smul_add_smul_sq`, `averagedAuxOp`,
  `averagedAuxOp_def`, `averagedAuxOp_apply`, `averagedAuxOp_sub_self`,
  `add_reduced_eq_convex_comb`, `averagedAuxOp_eq_self_of_mem_reducedFixedSet`,
  `dist_add_reduced_sq_le`.
- ,
  : `averagedContractionMargin`,
  `averagedContractionMargin_def`, `averagedContractionMargin_mem_Ioc`,
  `averagedContractionMargin_mem_Ioo`, `one_sub_le_mul_sq_of_not_subset_reducedFixedSet`,
  `dist_add_reduced_sq_le_mul_sq`, `dist_add_reduced_le_of_averaged_subregular`,
  `infDist_add_reduced_le`, `infDist_reducedTrajectory_le`.
- , ,
  , :
  `infDist_slow_step_reducedFixedSet_le`, `infDist_fast_step_averaged_le`,
  `averaged_error_step_le_comparisonMatrix`.
- , :
  `timescaleBound_averaged_pos`, `averaged_timescale_separation`,
  `averaged_timescale_separation_tendsto`, `averaged_timescale_separation_euclidean`,
  `exists_witness_averaged_not_contractive`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Hilbert-Space Affine Combinations and Auxiliary Averaged Operator -/

section AveragedOperatorAlgebra

/-- Hilbert-space affine-combination norm-square identity: for every real scalar $\alpha \in
\mathbb{R}$ and vectors $a, b$ in a real inner-product space,
$\|(1 - \alpha) a + \alpha b\|^2 = (1 - \alpha) \|a\|^2 + \alpha \|b\|^2 -
\alpha (1 - \alpha) \|a - b\|^2$. -/
theorem norm_sub_smul_add_smul_sq {ES : Type*} [SeminormedAddCommGroup ES]
    [InnerProductSpace ℝ ES] (α : ℝ) (a b : ES) :
    ‖(1 - α) • a + α • b‖ ^ 2 =
      (1 - α) * ‖a‖ ^ 2 + α * ‖b‖ ^ 2 - α * (1 - α) * ‖a - b‖ ^ 2 := by
  have hadd : ‖(1 - α) • a + α • b‖ ^ 2 =
      (1 - α) ^ 2 * ‖a‖ ^ 2 + (1 - α) * α * (2 * ⟪a, b⟫) + α ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2ab : 2 * ⟪a, b⟫ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by linarith [norm_sub_sq_real a b]
  rw [hadd, h2ab]
  ring

/-- Auxiliary operator $\mathcal{G}(x) = x + \frac{1}{\alpha} \mathcal{R}(x)$ associated to the
reduced step $x \mapsto x + \mathcal{R}(x)$ with averaging parameter $\alpha \in \mathbb{R}$. -/
noncomputable def averagedAuxOp {ES : Type*} [Add ES] [SMul ℝ ES]
    (α : ℝ) (R : ES → ES) (x : ES) : ES :=
  x + (1 / α) • R x

/-- Definitional unfolding of `averagedAuxOp`. -/
theorem averagedAuxOp_def {ES : Type*} [Add ES] [SMul ℝ ES]
    (α : ℝ) (R : ES → ES) (x : ES) :
    averagedAuxOp α R x = x + (1 / α) • R x := by rfl

@[simp, grind =]
theorem averagedAuxOp_apply {ES : Type*} [Add ES] [SMul ℝ ES]
    (α : ℝ) (R : ES → ES) (x : ES) :
    averagedAuxOp α R x = x + (1 / α) • R x := by rfl

/-- Step difference $\mathcal{G}(x) - x = \frac{1}{\alpha} \mathcal{R}(x)$ of the auxiliary
operator `averagedAuxOp`. -/
theorem averagedAuxOp_sub_self {ES : Type*} [AddCommGroup ES] [Module ℝ ES]
    (α : ℝ) (R : ES → ES) (x : ES) :
    averagedAuxOp α R x - x = (1 / α) • R x :=
  add_sub_cancel_left x ((1 / α) • R x)

/-- Convex-combination decomposition $x + \mathcal{R}(x) = (1 - \alpha) x + \alpha \mathcal{G}(x)$
whenever $\alpha \ne 0$. -/
theorem add_reduced_eq_convex_comb {ES : Type*} [AddCommGroup ES] [Module ℝ ES]
    {α : ℝ} (hα : α ≠ 0) (R : ES → ES) (x : ES) :
    x + R x = (1 - α) • x + α • averagedAuxOp α R x := by
  rw [averagedAuxOp_apply, smul_add, smul_smul, mul_one_div_cancel hα, one_smul, sub_smul,
    one_smul]
  abel

/-- Every point $\bar{x} \in X_{\mathrm{fix}}$ is a fixed point of `averagedAuxOp α R`. -/
theorem averagedAuxOp_eq_self_of_mem_reducedFixedSet {ES : Type*} [AddCommGroup ES] [Module ℝ ES]
    {X : Set ES} {R : ES → ES} (α : ℝ) {xBar : ES} (hxBar : xBar ∈ reducedFixedSet X R) :
    averagedAuxOp α R xBar = xBar := by
  rw [averagedAuxOp_apply, hxBar.2, smul_zero, add_zero]

end AveragedOperatorAlgebra

/-! ### Averaged and Metrically Subregular Reduced Dynamics -/

section ReducedAveragedSubregularSection

variable {ES : Type*}

/-- Averagedness and metric subregularity of the reduced operator $x \mapsto x + \mathcal{R}(x)$ on
$X$: the equilibrium set $X_{\mathrm{fix}} = \{x \in X \mid \mathcal{R}(x) = 0\}$ is nonempty and
closed, $\alpha \in (0, 1)$, $\mu \ge 1$, the auxiliary operator
$x \mapsto x + \frac{1}{\alpha} \mathcal{R}(x)$ is nonexpansive on $X$, and
$d_S(x, X_{\mathrm{fix}}) \le \mu \|\mathcal{R}(x)\|_S$ for all $x \in X$. -/
structure ReducedAveragedSubregular [NormedAddCommGroup ES] [Module ℝ ES]
    (X : Set ES) (R : ES → ES) (α μ : ℝ) : Prop where
  /-- Nonemptiness of the reduced fixed-point set $X_{\mathrm{fix}}$. -/
  nonempty_fixed : (reducedFixedSet X R).Nonempty
  /-- Closedness of the reduced fixed-point set $X_{\mathrm{fix}}$. -/
  isClosed_fixed : IsClosed (reducedFixedSet X R)
  /-- Membership of the averaging parameter $\alpha \in (0, 1)$. -/
  α_mem : α ∈ Ioo (0 : ℝ) 1
  /-- Lower bound $\mu \ge 1$ on the metric subregularity modulus. -/
  one_le_μ : 1 ≤ μ
  /-- Nonexpansiveness $d_S(x + \frac{1}{\alpha}\mathcal{R}(x),
  x' + \frac{1}{\alpha}\mathcal{R}(x')) \le \|x - x'\|_S$ on $X$. -/
  dist_averaged_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
    dist (x + (1 / α) • R x) (x' + (1 / α) • R x') ≤ ‖x - x'‖
  /-- Metric subregularity bound $d_S(x, X_{\mathrm{fix}}) \le \mu \|\mathcal{R}(x)\|_S$ on $X$. -/
  infDist_le_mul_norm : ∀ ⦃x : ES⦄, x ∈ X →
    Metric.infDist x (reducedFixedSet X R) ≤ μ * ‖R x‖

/-- Equivalence unfolding `ReducedAveragedSubregular` into its six constituent conditions. -/
theorem reducedAveragedSubregular_iff [NormedAddCommGroup ES] [Module ℝ ES]
    {X : Set ES} {R : ES → ES} {α μ : ℝ} :
    ReducedAveragedSubregular X R α μ ↔
      (reducedFixedSet X R).Nonempty ∧ IsClosed (reducedFixedSet X R) ∧
      α ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ μ ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
        dist (x + (1 / α) • R x) (x' + (1 / α) • R x') ≤ ‖x - x'‖) ∧
      (∀ ⦃x : ES⦄, x ∈ X → Metric.infDist x (reducedFixedSet X R) ≤ μ * ‖R x‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Norm-difference constructor for `ReducedAveragedSubregular`. -/
theorem ReducedAveragedSubregular.of_norm_sub_le [NormedAddCommGroup ES] [Module ℝ ES]
    {X : Set ES} {R : ES → ES} {α μ : ℝ}
    (h_ne : (reducedFixedSet X R).Nonempty) (h_cl : IsClosed (reducedFixedSet X R))
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ)
    (h_nonexp : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
      ‖(x + (1 / α) • R x) - (x' + (1 / α) • R x')‖ ≤ ‖x - x'‖)
    (h_subreg : ∀ ⦃x : ES⦄, x ∈ X → Metric.infDist x (reducedFixedSet X R) ≤ μ * ‖R x‖) :
    ReducedAveragedSubregular X R α μ :=
  ⟨h_ne, h_cl, hα, hμ, fun _ hx _ hx' ↦ by simpa [dist_eq_norm] using h_nonexp hx hx', h_subreg⟩

/-- Nonexpansiveness of `averagedAuxOp α R` on $X$ under `ReducedAveragedSubregular`. -/
theorem ReducedAveragedSubregular.dist_averagedAuxOp_le [NormedAddCommGroup ES] [Module ℝ ES]
    {X : Set ES} {R : ES → ES} {α μ : ℝ} (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {x' : ES} (hx' : x' ∈ X) :
    dist (averagedAuxOp α R x) (averagedAuxOp α R x') ≤ dist x x' := by
  simpa [averagedAuxOp_def, dist_eq_norm] using hAve.dist_averaged_le hx hx'

/-- In a proper normed space, the infimum distance from any $x \in ES$ to $X_{\mathrm{fix}}$ is
attained at some $\bar{x} \in X_{\mathrm{fix}}$. -/
theorem ReducedAveragedSubregular.exists_dist_eq_infDist [NormedAddCommGroup ES] [Module ℝ ES]
    [ProperSpace ES] {X : Set ES} {R : ES → ES} {α μ : ℝ}
    (hAve : ReducedAveragedSubregular X R α μ) (x : ES) :
    ∃ xBar ∈ reducedFixedSet X R, dist x xBar = Metric.infDist x (reducedFixedSet X R) := by
  obtain ⟨xBar, hxBar, hdist⟩ :=
    hAve.isClosed_fixed.exists_infDist_eq_dist hAve.nonempty_fixed x
  exact ⟨xBar, hxBar, hdist.symm⟩

/-- Whenever $X$ is closed and $\mathcal{R}$ is Lipschitz on $X$, the reduced equilibrium set
$X_{\mathrm{fix}} = \{x \in X \mid \mathcal{R}(x) = 0\}$ is automatically closed. -/
theorem isClosed_reducedFixedSet_of_lipschitz [NormedAddCommGroup ES]
    {X : Set ES} (hX : IsClosed X) {R : ES → ES} {LR : ℝ}
    (hLipR : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ‖R x - R x'‖ ≤ LR * ‖x - x'‖) :
    IsClosed (reducedFixedSet X R) := by
  have hCont : ContinuousOn R X := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let Lpos : ℝ := max LR 1
    have hLpos : 0 < Lpos := lt_of_lt_of_le zero_lt_one (le_max_right LR 1)
    refine ⟨ε / Lpos, div_pos hε hLpos, fun y hy hxy ↦ ?_⟩
    have hle : Lpos * dist y x < ε := by
      have hmul := mul_lt_mul_of_pos_left hxy hLpos
      rwa [mul_div_cancel₀ ε hLpos.ne'] at hmul
    calc dist (R y) (R x) = ‖R y - R x‖ := dist_eq_norm _ _
      _ ≤ LR * ‖y - x‖ := hLipR hy hx
      _ ≤ Lpos * dist y x := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (le_max_left LR 1) dist_nonneg
      _ < ε := hle
  have heq : reducedFixedSet X R = X ∩ R ⁻¹' ({0} : Set ES) := by
    ext x
    simp [mem_reducedFixedSet_iff]
  rw [heq]
  exact hCont.preimage_isClosed_of_isClosed hX isClosed_singleton

/-- Obstruction to strict contractivity: if $X_{\mathrm{fix}}$ contains two distinct equilibria,
then $x \mapsto x + \mathcal{R}(x)$ is not `ReducedContractive` on $X$ for any margin $c_S$. -/
theorem not_reducedContractive_of_nontrivial_reducedFixedSet [MetricSpace ES] [AddCommGroup ES]
    {X : Set ES} {R : ES → ES} {x₁ x₂ : ES}
    (hx₁ : x₁ ∈ reducedFixedSet X R) (hx₂ : x₂ ∈ reducedFixedSet X R) (hne : x₁ ≠ x₂)
    (cS : ℝ) : ¬ ReducedContractive X R cS := fun hContr ↦
  hne (hContr.eq_of_eq_zero hx₁.1 hx₁.2 hx₂.1 hx₂.2)

end ReducedAveragedSubregularSection

/-! ### Contraction Margin and Linear Convergence of the Reduced Operator -/

section ReducedLinearConvergence

/-- Effective contraction margin $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$ of an
$\alpha$-averaged, $\mu$-metrically subregular reduced operator. -/
noncomputable def averagedContractionMargin (α μ : ℝ) : ℝ :=
  1 - Real.sqrt (1 - (1 - α) / (α * μ ^ 2))

/-- Definitional unfolding of `averagedContractionMargin`. -/
theorem averagedContractionMargin_def (α μ : ℝ) :
    averagedContractionMargin α μ = 1 - Real.sqrt (1 - (1 - α) / (α * μ ^ 2)) := by rfl

/-- For every $\alpha \in (0, 1)$ and $\mu \ge 1$, the contraction margin satisfies
`averagedContractionMargin α μ ∈ Ioc 0 1`. -/
theorem averagedContractionMargin_mem_Ioc {α μ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) :
    averagedContractionMargin α μ ∈ Ioc (0 : ℝ) 1 := by
  rw [averagedContractionMargin_def, mem_Ioc]
  have hα0 : 0 < α := hα.1
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hfrac_pos : 0 < (1 - α) / (α * μ ^ 2) := by positivity
  have hrad_lt : 1 - (1 - α) / (α * μ ^ 2) < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - (1 - α) / (α * μ ^ 2)) < 1 := by
    by_cases hnn : 0 ≤ 1 - (1 - α) / (α * μ ^ 2)
    · simpa using Real.sqrt_lt_sqrt hnn hrad_lt
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hnn).le]
      exact zero_lt_one
  exact ⟨sub_pos.mpr hsqrt_lt, sub_le_self 1 (Real.sqrt_nonneg _)⟩

/-- Strict interior membership `averagedContractionMargin α μ ∈ Ioo 0 1` whenever $\alpha \in
(0, 1)$, $\mu \ge 1$, and $1 - \alpha < \alpha \mu^2$. -/
theorem averagedContractionMargin_mem_Ioo {α μ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) (hlt : 1 - α < α * μ ^ 2) :
    averagedContractionMargin α μ ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(averagedContractionMargin_mem_Ioc hα hμ).1, ?_⟩
  rw [averagedContractionMargin_def]
  have hα0 : 0 < α := hα.1
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hden : 0 < α * μ ^ 2 := by positivity
  have hfrac_lt : (1 - α) / (α * μ ^ 2) < 1 := (div_lt_one hden).mpr hlt
  exact sub_lt_self 1 (Real.sqrt_pos.mpr (sub_pos.mpr hfrac_lt))

private lemma nonneg_le_of_sq_le_sq_real {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  linarith [show b ^ 2 < a ^ 2 by nlinarith]

section InnerProductSpaceReduced

variable {ES : Type*} [NormedAddCommGroup ES] [InnerProductSpace ℝ ES]
  {X : Set ES} {R : ES → ES} {α μ : ℝ}

/-- Quadratic residual decrease toward any reduced fixed point $\bar{x} \in X_{\mathrm{fix}}$:
$d_S(x + \mathcal{R}(x), \bar{x})^2 \le d_S(x, \bar{x})^2 - \frac{1 - \alpha}{\alpha}
\|\mathcal{R}(x)\|_S^2$ for every $x \in X$. -/
theorem dist_add_reduced_sq_le (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {xBar : ES} (hxBar : xBar ∈ reducedFixedSet X R) :
    dist (x + R x) xBar ^ 2 ≤ dist x xBar ^ 2 - ((1 - α) / α) * ‖R x‖ ^ 2 := by
  have hα0 : 0 < α := hAve.α_mem.1
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hAve.α_mem.2.le
  have hdecomp : x + R x - xBar =
      (1 - α) • (x - xBar) + α • (averagedAuxOp α R x - xBar) := by
    rw [add_reduced_eq_convex_comb hα_ne R x]
    have hxBar_comb : xBar = (1 - α) • xBar + α • xBar := by
      rw [sub_smul, one_smul, sub_add_cancel]
    conv_lhs => rw [hxBar_comb]
    simp only [smul_sub]
    abel
  have hG_fix : averagedAuxOp α R xBar = xBar :=
    averagedAuxOp_eq_self_of_mem_reducedFixedSet α hxBar
  have hG_nonexp : ‖averagedAuxOp α R x - xBar‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 := by
    have hle : ‖averagedAuxOp α R x - xBar‖ ≤ ‖x - xBar‖ :=
      calc ‖averagedAuxOp α R x - xBar‖
          = dist (averagedAuxOp α R x) (averagedAuxOp α R xBar) := by rw [hG_fix, dist_eq_norm]
        _ ≤ dist x xBar := hAve.dist_averagedAuxOp_le hx hxBar.1
        _ = ‖x - xBar‖ := dist_eq_norm x xBar
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
  have hdiff_G : (x - xBar) - (averagedAuxOp α R x - xBar) = -((1 / α) • R x) := by
    rw [sub_sub_sub_cancel_right, ← neg_sub, averagedAuxOp_sub_self]
  have hdiff_sq : ‖(x - xBar) - (averagedAuxOp α R x - xBar)‖ ^ 2 =
      (1 / α ^ 2) * ‖R x‖ ^ 2 := by
    rw [hdiff_G, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hα0.le), mul_pow]
    ring
  have hquad : α * (1 - α) * ((1 / α ^ 2) * ‖R x‖ ^ 2) = ((1 - α) / α) * ‖R x‖ ^ 2 := by
    field_simp
  calc dist (x + R x) xBar ^ 2
      = ‖(1 - α) • (x - xBar) + α • (averagedAuxOp α R x - xBar)‖ ^ 2 := by
          rw [dist_eq_norm, hdecomp]
    _ = (1 - α) * ‖x - xBar‖ ^ 2 + α * ‖averagedAuxOp α R x - xBar‖ ^ 2 -
          α * (1 - α) * ‖(x - xBar) - (averagedAuxOp α R x - xBar)‖ ^ 2 :=
          norm_sub_smul_add_smul_sq α (x - xBar) (averagedAuxOp α R x - xBar)
    _ ≤ (1 - α) * ‖x - xBar‖ ^ 2 + α * ‖x - xBar‖ ^ 2 -
          α * (1 - α) * ((1 / α ^ 2) * ‖R x‖ ^ 2) := by
          rw [hdiff_sq]
          linarith [mul_le_mul_of_nonneg_left hG_nonexp hα0.le]
    _ = dist x xBar ^ 2 - ((1 - α) / α) * ‖R x‖ ^ 2 := by
          rw [hquad, dist_eq_norm]
          ring

/-- Squared distance decrease toward any metric projection $\bar{x} \in
\arg\min_{y \in X_{\mathrm{fix}}} d_S(x, y)$:
$d_S(x + \mathcal{R}(x), \bar{x})^2 \le \left(1 - \frac{1 - \alpha}{\alpha \mu^2}\right)
d_S(x, \bar{x})^2$. -/
theorem dist_add_reduced_sq_le_mul_sq (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {xBar : ES} (hxBar : xBar ∈ reducedFixedSet X R)
    (hxBar_dist : dist x xBar = Metric.infDist x (reducedFixedSet X R)) :
    dist (x + R x) xBar ^ 2 ≤ (1 - (1 - α) / (α * μ ^ 2)) * dist x xBar ^ 2 := by
  have hα0 : 0 < α := hAve.α_mem.1
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hAve.α_mem.2.le
  have hμ0 : 0 < μ := zero_lt_one.trans_le hAve.one_le_μ
  have hsubreg : dist x xBar ≤ μ * ‖R x‖ := by
    rw [hxBar_dist]
    exact hAve.infDist_le_mul_norm hx
  have hsubreg_sq : dist x xBar ^ 2 ≤ μ ^ 2 * ‖R x‖ ^ 2 := by
    have hle := sq_le_sq₀ dist_nonneg (mul_nonneg hμ0.le (norm_nonneg _)) |>.mpr hsubreg
    rwa [mul_pow] at hle
  have hdiv_le : dist x xBar ^ 2 / μ ^ 2 ≤ ‖R x‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hμ0)).mpr (by linarith)
  have hterm_le : ((1 - α) / (α * μ ^ 2)) * dist x xBar ^ 2 ≤ ((1 - α) / α) * ‖R x‖ ^ 2 := by
    have hrw : ((1 - α) / (α * μ ^ 2)) * dist x xBar ^ 2 =
        ((1 - α) / α) * (dist x xBar ^ 2 / μ ^ 2) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hdiv_le (div_nonneg h1mα hα0.le)
  linarith [dist_add_reduced_sq_le hAve hx hxBar]

/-- Whenever $X$ contains at least one non-equilibrium state $x \in X \setminus X_{\mathrm{fix}}$ in
a proper space, the parameters of `ReducedAveragedSubregular` automatically satisfy
$1 - \alpha \le \alpha \mu^2$ (nonnegative radicand in `averagedContractionMargin`). -/
theorem one_sub_le_mul_sq_of_not_subset_reducedFixedSet [ProperSpace ES]
    (hAve : ReducedAveragedSubregular X R α μ) (hnot : ¬ X ⊆ reducedFixedSet X R) :
    1 - α ≤ α * μ ^ 2 := by
  obtain ⟨x, hx, hx_not⟩ := not_subset.mp hnot
  obtain ⟨xBar, hxBar, hxBar_dist⟩ := hAve.exists_dist_eq_infDist x
  have hne : x ≠ xBar := fun heq ↦ hx_not (heq ▸ hxBar)
  have hdist_pos : 0 < dist x xBar ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
  have hsq := dist_add_reduced_sq_le_mul_sq hAve hx hxBar hxBar_dist
  have hrad_nn : 0 ≤ 1 - (1 - α) / (α * μ ^ 2) :=
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq) hdist_pos
  have hden : 0 < α * μ ^ 2 := by
    have := hAve.α_mem.1
    have : 0 < μ := zero_lt_one.trans_le hAve.one_le_μ
    positivity
  exact (div_le_one hden).mp (by linarith)

/-- **Linear convergence of the averaged and metrically subregular reduced operator**: under
`ReducedAveragedSubregular X R α μ`, for every $x \in X$ and every closest reduced fixed point
$\bar{x} \in X_{\mathrm{fix}}$ satisfying $d_S(x, \bar{x}) = d_S(x, X_{\mathrm{fix}})$,
$$d_S(x + \mathcal{R}(x), \bar{x}) \le (1 - c_S) d_S(x, \bar{x})$$
with $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$. -/
theorem dist_add_reduced_le_of_averaged_subregular (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {xBar : ES} (hxBar : xBar ∈ reducedFixedSet X R)
    (hxBar_dist : dist x xBar = Metric.infDist x (reducedFixedSet X R)) :
    dist (x + R x) xBar ≤ (1 - averagedContractionMargin α μ) * dist x xBar := by
  let q : ℝ := 1 - (1 - α) / (α * μ ^ 2)
  have h1mcS : 1 - averagedContractionMargin α μ = Real.sqrt q := by
    rw [averagedContractionMargin_def]
    ring
  rw [h1mcS]
  have hsq : dist (x + R x) xBar ^ 2 ≤ q * dist x xBar ^ 2 :=
    dist_add_reduced_sq_le_mul_sq hAve hx hxBar hxBar_dist
  by_cases hq : 0 ≤ q
  · refine nonneg_le_of_sq_le_sq_real (mul_nonneg (Real.sqrt_nonneg q) dist_nonneg) ?_
    rwa [mul_pow, Real.sq_sqrt hq]
  · have hq_neg : q < 0 := not_le.mp hq
    have hprod_le : q * dist x xBar ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hq_neg.le (sq_nonneg _)
    have hstep_sq : dist (x + R x) xBar ^ 2 ≤ 0 := hsq.trans hprod_le
    have hstep_zero : dist (x + R x) xBar = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hstep_sq (sq_nonneg _))
    rw [hstep_zero, Real.sqrt_eq_zero_of_nonpos hq_neg.le, zero_mul]

/-- Point-to-set contraction $d_S(x + \mathcal{R}(x), X_{\mathrm{fix}}) \le (1 - c_S)
d_S(x, X_{\mathrm{fix}})$ for every $x \in X$ in a proper real inner-product space. -/
theorem infDist_add_reduced_le [ProperSpace ES] (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) :
    Metric.infDist (x + R x) (reducedFixedSet X R) ≤
      (1 - averagedContractionMargin α μ) * Metric.infDist x (reducedFixedSet X R) := by
  obtain ⟨xBar, hxBar, hxBar_dist⟩ := hAve.exists_dist_eq_infDist x
  calc Metric.infDist (x + R x) (reducedFixedSet X R)
      ≤ dist (x + R x) xBar := Metric.infDist_le_dist_of_mem hxBar
    _ ≤ (1 - averagedContractionMargin α μ) * dist x xBar :=
        dist_add_reduced_le_of_averaged_subregular hAve hx hxBar hxBar_dist
    _ = (1 - averagedContractionMargin α μ) * Metric.infDist x (reducedFixedSet X R) := by
        rw [hxBar_dist]

/-- Geometric point-to-set decay of the standalone reduced trajectory $x_{t+1} = x_t +
\mathcal{R}(x_t)$ toward $X_{\mathrm{fix}}$. -/
theorem infDist_reducedTrajectory_le {EF : Type*} [PseudoMetricSpace EF] [ProperSpace ES]
    {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF} {Zeq : ES → Set EF} {Lfix : ℝ}
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R) (hAve : ReducedAveragedSubregular X R α μ)
    {x₀ : ES} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Metric.infDist (reducedTrajectory R x₀ t) (reducedFixedSet X R) ≤
      (1 - averagedContractionMargin α μ) ^ t *
        Metric.infDist x₀ (reducedFixedSet X R) := by
  have h1mcS_nn : 0 ≤ 1 - averagedContractionMargin α μ :=
    sub_nonneg.mpr (averagedContractionMargin_mem_Ioc hAve.α_mem hAve.one_le_μ).2
  induction t with
  | zero => simp
  | succ t ih =>
    have hxt := hInv.reducedTrajectory_mem hFix hRed hx₀ t
    calc Metric.infDist (reducedTrajectory R x₀ (t + 1)) (reducedFixedSet X R)
        = Metric.infDist (reducedTrajectory R x₀ t + R (reducedTrajectory R x₀ t))
            (reducedFixedSet X R) := by rw [reducedTrajectory_succ]
      _ ≤ (1 - averagedContractionMargin α μ) *
            Metric.infDist (reducedTrajectory R x₀ t) (reducedFixedSet X R) :=
          infDist_add_reduced_le hAve hxt
      _ ≤ (1 - averagedContractionMargin α μ) *
            ((1 - averagedContractionMargin α μ) ^ t *
              Metric.infDist x₀ (reducedFixedSet X R)) :=
          mul_le_mul_of_nonneg_left ih h1mcS_nn
      _ = (1 - averagedContractionMargin α μ) ^ (t + 1) *
            Metric.infDist x₀ (reducedFixedSet X R) := by rw [pow_succ', mul_assoc]

end InnerProductSpaceReduced

end ReducedLinearConvergence

/-! ### Coupled One-Step Bounds and Main Averaged Timescale Separation Theorem -/

section AveragedTimescaleSeparation

/-- Strict positivity of the admissible timescale threshold $\bar{\delta}$ when $c_S =
\mathrm{averagedContractionMargin}(\alpha, \mu)$ for $\alpha \in (0, 1)$, $\mu \ge 1$, $c_F < 1$,
and positive Lipschitz constants. -/
theorem timescaleBound_averaged_pos {α μ cF Lfix LS LR : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) (hcF : cF < 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    0 < timescaleBound (averagedContractionMargin α μ) cF Lfix LS LR :=
  timescaleBound_pos (averagedContractionMargin_mem_Ioc hα hμ).1 hcF hLfix hLS hLR

private lemma exists_strict_margin_below_timescaleBound {cS cF Lfix LS LR δ : ℝ}
    (hcS : cS ∈ Ioc (0 : ℝ) 1) (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR)
    (hδ0 : 0 < δ) (hδ : δ < timescaleBound cS cF Lfix LS LR) :
    ∃ cS' ∈ Ioo (0 : ℝ) 1, cS' ≤ cS ∧ δ < timescaleBound cS' cF Lfix LS LR := by
  rcases hcS.2.lt_or_eq with hlt | rfl
  · exact ⟨cS, ⟨hcS.1, hlt⟩, le_rfl, hδ⟩
  · let A : ℝ := Lfix * LS
    have hA : 0 < A := mul_pos hLfix hLS
    have hden1 : 0 < A * (1 + LR) := by positivity
    rw [timescaleBound_def] at hδ
    have hmul : δ * (A * (1 + LR)) < 1 - cF := (lt_div_iff₀ hden1).mp (by simpa [A] using hδ)
    have hgap : δ * A * LR < 1 - cF - δ * A := by linarith
    have hpos_num : 0 < δ * A * LR := by positivity
    have hpos_den : 0 < 1 - cF - δ * A := hpos_num.trans hgap
    let r : ℝ := (δ * A * LR) / (1 - cF - δ * A)
    have hr0 : 0 < r := div_pos hpos_num hpos_den
    have hr1 : r < 1 := (div_lt_one hpos_den).mpr hgap
    let cS' : ℝ := (r + 1) / 2
    have hcS'_pos : 0 < cS' := by dsimp [cS']; linarith
    have hcS'_lt : cS' < 1 := by dsimp [cS']; linarith
    have hr_lt : r < cS' := by dsimp [cS']; linarith
    refine ⟨cS', ⟨hcS'_pos, hcS'_lt⟩, hcS'_lt.le, ?_⟩
    rw [timescaleBound_def]
    have hden' : 0 < Lfix * LS * (cS' + LR) := by positivity
    rw [lt_div_iff₀ hden']
    have hmul_r : δ * A * LR < cS' * (1 - cF - δ * A) := (div_lt_iff₀ hpos_den).mp hr_lt
    dsimp [A] at hmul_r
    linarith

section CoupledTheorems

variable {ES EF : Type*}
  [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
  [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
  {X : Set ES} {Z : Set EF} {S : ES → EF → ES} {F : ES → EF → EF}
  {Zeq : ES → Set EF} {R : ES → ES} {Lfix cF LS LR α μ δ : ℝ}

/-- Slow-state one-step point-to-set contraction-perturbation inequality:
$d_S(x + \delta \mathcal{S}(x, z), X_{\mathrm{fix}}) \le
  (1 - \delta c_S) d_S(x, X_{\mathrm{fix}}) + \delta L_{\mathcal{S}} d_F(z, Z_{\mathrm{FIX}}(x))$
with $c_S = \mathrm{averagedContractionMargin}(\alpha, \mu)$. -/
theorem infDist_slow_step_reducedFixedSet_le
    (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Metric.infDist (x + δ • S x z) (reducedFixedSet X R) ≤
      (1 - δ * averagedContractionMargin α μ) * Metric.infDist x (reducedFixedSet X R) +
        δ * LS * Metric.infDist z (Zeq x) := by
  let cS := averagedContractionMargin α μ
  obtain ⟨xBar, hxBar, hxBar_dist⟩ := hAve.exists_dist_eq_infDist x
  obtain ⟨zBar, hzBar, hzBar_dist⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hR_eq : R x = S x zBar := hRed hx hzBarZ hzBar
  have hdecomp : x + δ • S x z - xBar =
      (1 - δ) • (x - xBar) + δ • ((x + R x) - xBar) + δ • (S x z - S x zBar) := by
    rw [hR_eq]
    module
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hRed_step := dist_add_reduced_le_of_averaged_subregular hAve hx hxBar hxBar_dist
  calc Metric.infDist (x + δ • S x z) (reducedFixedSet X R)
      ≤ dist (x + δ • S x z) xBar := Metric.infDist_le_dist_of_mem hxBar
    _ = ‖(1 - δ) • (x - xBar) + δ • ((x + R x) - xBar) + δ • (S x z - S x zBar)‖ := by
          rw [dist_eq_norm, hdecomp]
    _ ≤ ‖(1 - δ) • (x - xBar)‖ + ‖δ • ((x + R x) - xBar)‖ +
          ‖δ • (S x z - S x zBar)‖ := norm_add₃_le
    _ = (1 - δ) * dist x xBar + δ * dist (x + R x) xBar + δ * ‖S x z - S x zBar‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1mδ, Real.norm_of_nonneg hδ.1,
            dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - δ) * dist x xBar + δ * ((1 - cS) * dist x xBar) + δ * (LS * ‖z - zBar‖) := by
          linarith [mul_le_mul_of_nonneg_left hRed_step hδ.1,
            mul_le_mul_of_nonneg_left (hLip.norm_slow_sub_le hx hz hzBarZ) hδ.1]
    _ = (1 - δ * cS) * Metric.infDist x (reducedFixedSet X R) +
          δ * LS * Metric.infDist z (Zeq x) := by
          rw [hxBar_dist, ← dist_eq_norm z zBar, hzBar_dist]
          ring

/-- Fast-manifold one-step contraction-perturbation inequality in the averaged reduced setting:
$d_F(\mathcal{F}(x, z), Z_{\mathrm{FIX}}(x + \delta \mathcal{S}(x, z))) \le
  \delta L_{\mathrm{FIX}} L_{\mathcal{R}} d_S(x, X_{\mathrm{fix}}) +
    (c_F + \delta L_{\mathrm{FIX}} L_{\mathcal{S}}) d_F(z, Z_{\mathrm{FIX}}(x))$. -/
theorem infDist_fast_step_averaged_le
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Metric.infDist (F x z) (Zeq (x + δ • S x z)) ≤
      δ * Lfix * LR * Metric.infDist x (reducedFixedSet X R) +
        (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by
  let x' := x + δ • S x z
  have hx' : x' ∈ X := hInv.slow_mem hx hz hδ
  obtain ⟨xBar, hxBar, hxBar_dist⟩ := hAve.exists_dist_eq_infDist x
  obtain ⟨zFx, hzFx, hzFx_dist⟩ := hFix.exists_dist_eq_infDist hx (F x z)
  obtain ⟨zBar, hzBar, hzBar_dist⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hR_eq : R x = S x zBar := hRed hx hzBarZ hzBar
  have hdist_xx' : dist x x' = δ * ‖S x z‖ := by
    change dist x (x + δ • S x z) = δ * ‖S x z‖
    rw [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.1]
  have hS_decomp : S x z = (S x z - S x zBar) + (R x - R xBar) := by
    rw [hxBar.2, hR_eq, sub_zero, sub_add_cancel]
  have hS_norm : ‖S x z‖ ≤
      LS * Metric.infDist z (Zeq x) + LR * Metric.infDist x (reducedFixedSet X R) := by
    calc ‖S x z‖ = ‖(S x z - S x zBar) + (R x - R xBar)‖ := congr_arg norm hS_decomp
      _ ≤ ‖S x z - S x zBar‖ + ‖R x - R xBar‖ := norm_add_le _ _
      _ ≤ LS * ‖z - zBar‖ + LR * ‖x - xBar‖ :=
          add_le_add (hLip.norm_slow_sub_le hx hz hzBarZ) (hLip.norm_reduced_sub_le hx hxBar.1)
      _ = LS * Metric.infDist z (Zeq x) + LR * Metric.infDist x (reducedFixedSet X R) := by
          rw [← dist_eq_norm z zBar, hzBar_dist, ← dist_eq_norm x xBar, hxBar_dist]
  calc Metric.infDist (F x z) (Zeq x')
      ≤ Metric.infDist zFx (Zeq x') + dist (F x z) zFx := Metric.infDist_le_infDist_add_dist
    _ ≤ Lfix * dist x x' + Metric.infDist (F x z) (Zeq x) := by
          rw [hzFx_dist]
          exact add_le_add (hFix.infDist_le hx hx' hzFx) le_rfl
    _ ≤ δ * Lfix * ‖S x z‖ + cF * Metric.infDist z (Zeq x) := by
          rw [hdist_xx']
          linarith [hPara.infDist_map_le hx hz]
    _ ≤ δ * Lfix * (LS * Metric.infDist z (Zeq x) +
            LR * Metric.infDist x (reducedFixedSet X R)) + cF * Metric.infDist z (Zeq x) :=
          add_le_add (mul_le_mul_of_nonneg_left hS_norm (mul_nonneg hδ.1 hFix.Lfix_pos.le)) le_rfl
    _ = δ * Lfix * LR * Metric.infDist x (reducedFixedSet X R) +
          (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by ring

/-- Coordinatewise $2 \times 2$ comparison-matrix evolution of the slow and fast point-to-set
distances along any interconnected trajectory under `ReducedAveragedSubregular`. -/
theorem averaged_error_step_le_comparisonMatrix
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (i : Fin 2) :
    ![Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).1 (reducedFixedSet X R),
      Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).2
        (Zeq (interconnectedTrajectory δ S F x₀ z₀ (t + 1)).1)] i ≤
      (comparisonMatrix δ (averagedContractionMargin α μ) cF Lfix LS LR *ᵥ
        ![Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R),
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
            (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]) i := by
  obtain ⟨hxt, hzt⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ t
  fin_cases i
  · simpa [comparisonMatrix_mulVec_zero] using
      infDist_slow_step_reducedFixedSet_le hFix hRed hLip hAve hxt hzt hδ
  · simpa [comparisonMatrix_mulVec_one] using
      infDist_fast_step_averaged_le hInv hFix hPara hRed hLip hAve hxt hzt hδ

/-- **Deterministic averaged and metrically subregular timescale separation**: under forward
invariance, a Lipschitz fast fixed-point manifold, fast paracontractivity, a reduced operator,
Lipschitz coupling, and $\alpha$-averagedness with $\mu$-metric subregularity of $x \mapsto x +
\mathcal{R}(x)$, let $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$ and
$\bar{\delta} = \frac{c_S (1 - c_F)}{L_{\mathrm{FIX}} L_{\mathcal{S}} (c_S + L_{\mathcal{R}})}$.
For every timescale parameter $\delta \in (0, \min\{\bar{\delta}, 1\})$, there exist $C > 0$ and
$\rho \in (0, 1)$ such that every trajectory starting at $(x_0, z_0) \in X \times Z$ satisfies
$$\left\|\begin{bmatrix} d_S(x_t, X_{\mathrm{fix}}) \\ d_F(z_t, Z_{\mathrm{FIX}}(x_t))
  \end{bmatrix}\right\|
  \le C \rho^t \left\|\begin{bmatrix} d_S(x_0, X_{\mathrm{fix}}) \\
    d_F(z_0, Z_{\mathrm{FIX}}(x_0)) \end{bmatrix}\right\|$$
for all $t \in \mathbb{N}$. -/
theorem averaged_timescale_separation
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound (averagedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
        ‖WithLp.toLp 2
          ![Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R),
            Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]‖ ≤
        C * ρ ^ t *
          ‖WithLp.toLp 2
            ![Metric.infDist x₀ (reducedFixedSet X R), Metric.infDist z₀ (Zeq x₀)]‖ := by
  obtain ⟨hδ_bound, hδ_one⟩ := lt_min_iff.mp hδ.2
  have hcS_Ioc := averagedContractionMargin_mem_Ioc hAve.α_mem hAve.one_le_μ
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ'_bound⟩ :=
    exists_strict_margin_below_timescaleBound hcS_Ioc
      hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ.1 hδ_bound
  have hδ' : δ ∈ Ioo 0 (min (timescaleBound cS' cF Lfix LS LR) 1) :=
    ⟨hδ.1, lt_min hδ'_bound hδ_one⟩
  obtain ⟨C, hC, ρ, hρ, hRate⟩ :=
    exists_linear_rate_of_coupled_bounds hcS'_mem hPara.cF_mem
      hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ'
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ_one.le⟩
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  refine hRate
    (fun k ↦ Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ k).1 (reducedFixedSet X R))
    (fun k ↦ Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ k).2
      (Zeq (interconnectedTrajectory δ S F x₀ z₀ k).1))
    (fun _ ↦ Metric.infDist_nonneg) (fun _ ↦ Metric.infDist_nonneg)
    (fun k ↦ ?_) (fun k ↦ ?_) t
  · obtain ⟨hxk, hzk⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ_Icc k
    have hstep := infDist_slow_step_reducedFixedSet_le hFix hRed hLip hAve hxk hzk hδ_Icc
    have hcoeff : 1 - δ * averagedContractionMargin α μ ≤ 1 - δ * cS' := by
      nlinarith [hδ.1, hcS'_le]
    exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff Metric.infDist_nonneg) le_rfl)
  · obtain ⟨hxk, hzk⟩ := hInv.interconnectedTrajectory_mem hx₀ hz₀ hδ_Icc k
    exact infDist_fast_step_averaged_le hInv hFix hPara hRed hLip hAve hxk hzk hδ_Icc

/-- Componentwise geometric bounds and asymptotic convergence $d_S(x_t, X_{\mathrm{fix}}) \to 0$,
$d_F(z_t, Z_{\mathrm{FIX}}(x_t)) \to 0$ under the hypotheses of
`averaged_timescale_separation`. -/
theorem averaged_timescale_separation_tendsto
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound (averagedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z →
        (∀ t : ℕ,
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R) ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2
                ![Metric.infDist x₀ (reducedFixedSet X R), Metric.infDist z₀ (Zeq x₀)]‖ ∧
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1) ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2
                ![Metric.infDist x₀ (reducedFixedSet X R), Metric.infDist z₀ (Zeq x₀)]‖) ∧
        Tendsto (fun t ↦
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R))
          atTop (𝓝 0) ∧
        Tendsto (fun t ↦
          Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
            (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)) atTop (𝓝 0) := by
  obtain ⟨C, hC, ρ, hρ, hBound⟩ :=
    averaged_timescale_separation hInv hFix hPara hRed hLip hAve hδ
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ ↦ ?_⟩
  let e₀ : ℝ :=
    ‖WithLp.toLp 2 ![Metric.infDist x₀ (reducedFixedSet X R), Metric.infDist z₀ (Zeq x₀)]‖
  have hcomp : ∀ t : ℕ,
      Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R) ≤
        C * ρ ^ t * e₀ ∧
      Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
          (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1) ≤ C * ρ ^ t * e₀ := fun t ↦ by
    let v : Fin 2 → ℝ :=
      ![Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R),
        Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
          (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]
    have hv0 : v 0 ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 0
    have hv1 : v 1 ≤ ‖WithLp.toLp 2 v‖ := by
      simpa [v, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg] using
        PiLp.norm_apply_le (WithLp.toLp 2 v) 1
    exact ⟨hv0.trans (hBound hx₀ hz₀ t), hv1.trans (hBound hx₀ hz₀ t)⟩
  have hrhs_lim : Tendsto (fun t : ℕ ↦ C * ρ ^ t * e₀) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C).mul_const e₀
  exact ⟨hcomp,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ (hcomp t).1) hrhs_lim,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ (hcomp t).2) hrhs_lim⟩

end CoupledTheorems

/-- Euclidean specialization of `averaged_timescale_separation` on `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin m)`. -/
theorem averaged_timescale_separation_euclidean {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Z : Set (EuclideanSpace ℝ (Fin m))}
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Zeq : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lfix cF LS LR α μ δ : ℝ}
    (hInv : ForwardInvariant X Z S F) (hFix : FastFixedPointManifold X Z F Zeq Lfix)
    (hPara : FastParacontractive X Z F Zeq cF) (hRed : IsReducedOperator X Z S Zeq R)
    (hLip : InterconnectionLipschitz X Z S R LS LR)
    (hAve : ReducedAveragedSubregular X R α μ)
    (hδ : δ ∈ Ioo 0 (min (timescaleBound (averagedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ X →
      ∀ ⦃z₀ : EuclideanSpace ℝ (Fin m)⦄, z₀ ∈ Z → ∀ t : ℕ,
        ‖WithLp.toLp 2
          ![Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).1 (reducedFixedSet X R),
            Metric.infDist (interconnectedTrajectory δ S F x₀ z₀ t).2
              (Zeq (interconnectedTrajectory δ S F x₀ z₀ t).1)]‖ ≤
        C * ρ ^ t *
          ‖WithLp.toLp 2
            ![Metric.infDist x₀ (reducedFixedSet X R), Metric.infDist z₀ (Zeq x₀)]‖ :=
  averaged_timescale_separation hInv hFix hPara hRed hLip hAve hδ

end AveragedTimescaleSeparation

/-! ### Non-Contractive Intended-Domain Witness -/

section NonContractiveWitness

private def witnessAvgSlowMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ), 0], ![0, 3]]

private lemma posDef_witnessAvgSlowMatrix : witnessAvgSlowMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (witnessAvgSlowMatrix *ᵥ x) = 2 * x 0 ^ 2 + 3 * x 1 ^ 2 := by
    simp [witnessAvgSlowMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hsum]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    positivity
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    positivity

private abbrev WitnessAvgSlowSpace : Type :=
  WithInnerForm (Fin 2 → ℝ) (posDefBilinForm witnessAvgSlowMatrix)
    (isInnerProductForm_posDefBilinForm posDef_witnessAvgSlowMatrix)

private abbrev WitnessAvgFastSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Non-degenerate coupled $\mathbb{R}^2 \times \mathbb{R}^2$ system equipped with an anisotropic
inner-product norm on the slow space (`diag(2, 3)`), proper closed unbounded forward-invariant sets
$X = \{x \mid x_0 \ge 0, x_1 \ge 0\}$ and $Z = \{z \mid z_0 \ge 0\}$, a non-singleton
$1$-dimensional fast equilibrium line $Z_{\mathrm{FIX}}(x) = \{z \mid z_0 = x_0\}$, and a continuum
slow equilibrium ray $X_{\mathrm{fix}} = \{x \mid x_0 = 0, x_1 \ge 0\}$ containing distinct
equilibria so that `ReducedContractive X R cS` fails for every $c_S \in \mathbb{R}$, while
`ReducedAveragedSubregular` holds with $\alpha = 16/25$, $\mu = 5/4$, $c_S = 1/5$,
$\bar{\delta} = 1/5$, and $\delta = 1/10$. -/
theorem exists_witness_averaged_not_contractive :
    ∃ (ES EF : Type)
      (_ : NormedAddCommGroup ES) (_ : InnerProductSpace ℝ ES) (_ : FiniteDimensional ℝ ES)
      (_ : NormedAddCommGroup EF) (_ : InnerProductSpace ℝ EF) (_ : FiniteDimensional ℝ EF)
      (X : Set ES) (Z : Set EF) (S : ES → EF → ES) (F : ES → EF → EF)
      (Zeq : ES → Set EF) (R : ES → ES) (Lfix cF LS LR α μ δ : ℝ),
      X.Nonempty ∧ X ≠ univ ∧ Z.Nonempty ∧
      (∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂) ∧
      (∃ x₁ ∈ reducedFixedSet X R, ∃ x₂ ∈ reducedFixedSet X R, x₁ ≠ x₂) ∧
      (¬ ∃ cS : ℝ, ReducedContractive X R cS) ∧
      ForwardInvariant X Z S F ∧ FastFixedPointManifold X Z F Zeq Lfix ∧
      FastParacontractive X Z F Zeq cF ∧ IsReducedOperator X Z S Zeq R ∧
      InterconnectionLipschitz X Z S R LS LR ∧ ReducedAveragedSubregular X R α μ ∧
      δ ∈ Ioo 0 (min (timescaleBound (averagedContractionMargin α μ) cF Lfix LS LR) 1) := by
  let B := posDefBilinForm witnessAvgSlowMatrix
  let hB := isInnerProductForm_posDefBilinForm posDef_witnessAvgSlowMatrix
  let X : Set WitnessAvgSlowSpace := {x | 0 ≤ x.ofForm 0 ∧ 0 ≤ x.ofForm 1}
  let Z : Set WitnessAvgFastSpace := {z | 0 ≤ z.ofLp 0}
  let S : WitnessAvgSlowSpace → WitnessAvgFastSpace → WitnessAvgSlowSpace := fun x z ↦
    ⟨![-x.ofForm 0 + (1 / 5 : ℝ) * z.ofLp 0, 0]⟩
  let F : WitnessAvgSlowSpace → WitnessAvgFastSpace → WitnessAvgFastSpace := fun x z ↦
    WithLp.toLp 2 ![(1 / 2 : ℝ) * z.ofLp 0 + (1 / 2 : ℝ) * x.ofForm 0, z.ofLp 1]
  let Zeq : WitnessAvgSlowSpace → Set WitnessAvgFastSpace := fun x ↦ {z | z.ofLp 0 = x.ofForm 0}
  let R : WitnessAvgSlowSpace → WitnessAvgSlowSpace := fun x ↦ ⟨![-(4 / 5 : ℝ) * x.ofForm 0, 0]⟩
  have hofForm_cont : Continuous (fun x : WitnessAvgSlowSpace ↦ x.ofForm) :=
    (withInnerFormLinearEquiv B hB).symm.toLinearMap.continuous_of_finiteDimensional
  have hX_closed : IsClosed X :=
    (isClosed_Ici.preimage ((continuous_apply 0).comp hofForm_cont)).inter
      (isClosed_Ici.preimage ((continuous_apply 1).comp hofForm_cont))
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hInv : ForwardInvariant X Z S F := by
    refine ⟨hX_closed, hZ_closed, fun x hx z hz δ hδ ↦ ⟨?_, ?_⟩, fun x hx z hz ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ x.ofForm 0 + δ * (-x.ofForm 0 + (1 / 5 : ℝ) * z.ofLp 0)
      have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
      nlinarith [hδ.1, mul_nonneg h1mδ hx0]
    · have hx1 : 0 ≤ x.ofForm 1 := hx.2
      change 0 ≤ x.ofForm 1 + δ * 0
      linarith
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ (1 / 2 : ℝ) * z.ofLp 0 + (1 / 2 : ℝ) * x.ofForm 0
      linarith
  have hinfDist_Zeq : ∀ (x : WitnessAvgSlowSpace) (z : WitnessAvgFastSpace),
      Metric.infDist z (Zeq x) = |z.ofLp 0 - x.ofForm 0| := fun x z ↦ by
    let proj : WitnessAvgFastSpace := WithLp.toLp 2 ![x.ofForm 0, z.ofLp 1]
    have hproj_mem : proj ∈ Zeq x := rfl
    refine le_antisymm ?_ ?_
    · calc Metric.infDist z (Zeq x) ≤ dist z proj := Metric.infDist_le_dist_of_mem hproj_mem
        _ = |z.ofLp 0 - x.ofForm 0| := by
          rw [EuclideanSpace.dist_eq]
          simpa [proj, Fin.sum_univ_two, Real.dist_eq] using Real.sqrt_sq_eq_abs _
    · rw [Metric.le_infDist ⟨proj, hproj_mem⟩]
      intro y hy
      change y.ofLp 0 = x.ofForm 0 at hy
      rw [EuclideanSpace.dist_eq, ← hy]
      have hsq : (z.ofLp 0 - y.ofLp 0) ^ 2 ≤
          dist (z.ofLp 0) (y.ofLp 0) ^ 2 + dist (z.ofLp 1) (y.ofLp 1) ^ 2 := by
        simp only [Real.dist_eq, sq_abs]
        linarith [sq_nonneg (z.ofLp 1 - y.ofLp 1)]
      simpa [Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hnorm_slow_sq : ∀ u : WitnessAvgSlowSpace,
      ‖u‖ ^ 2 = 2 * u.ofForm 0 ^ 2 + 3 * u.ofForm 1 ^ 2 := fun u ↦ by
    rw [norm_withInnerForm, formNorm_sq hB u.ofForm]
    simp [witnessAvgSlowMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hnorm_fast_sq : ∀ w : WitnessAvgFastSpace,
      ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hFix : FastFixedPointManifold X Z F Zeq 1 := by
    refine ⟨fun x hx z hz ↦ ?_, fun x _ ↦ ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl⟩,
      fun x _ ↦ isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const,
      fun x _ z hz ↦ ?_, zero_lt_one, fun x _ x' _ z hz ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      change z.ofLp 0 = x.ofForm 0 at hz
      change 0 ≤ z.ofLp 0
      linarith
    · change z.ofLp 0 = x.ofForm 0 at hz
      ext i
      fin_cases i <;> simp [F, hz]
      ring
    · change z.ofLp 0 = x.ofForm 0 at hz
      rw [hinfDist_Zeq, hz, one_mul, dist_eq_norm]
      refine nonneg_le_of_sq_le_sq_real (norm_nonneg _) ?_
      rw [sq_abs, hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 0 - x'.ofForm 0), sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
  have hPara : FastParacontractive X Z F Zeq (1 / 2) := by
    refine ⟨by constructor <;> norm_num, fun x _ z _ ↦ ?_⟩
    rw [hinfDist_Zeq, hinfDist_Zeq]
    have heq : (F x z).ofLp 0 - x.ofForm 0 = (1 / 2 : ℝ) * (z.ofLp 0 - x.ofForm 0) := by
      simp [F]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hRed : IsReducedOperator X Z S Zeq R := fun x _ z _ hz ↦ by
    change z.ofLp 0 = x.ofForm 0 at hz
    ext i
    fin_cases i <;> simp [R, S, hz]
    ring
  have hLip : InterconnectionLipschitz X Z S R (1 / 2) (4 / 5) := by
    refine ⟨by norm_num, by norm_num, fun x _ z _ z' _ ↦ ?_, fun x _ x' _ ↦ ?_⟩
    · refine nonneg_le_of_sq_le_sq_real (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      have hsub0 : (S x z - S x z').ofForm 0 = (1 / 5 : ℝ) * (z.ofLp 0 - z'.ofLp 0) := by
        simp [S]
        ring
      have hsub1 : (S x z - S x z').ofForm 1 = 0 := by simp [S]
      rw [hnorm_slow_sq, hsub0, hsub1, mul_pow (1 / 2 : ℝ), hnorm_fast_sq (z - z')]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (z.ofLp 0 - z'.ofLp 0), sq_nonneg (z.ofLp 1 - z'.ofLp 1)]
    · refine nonneg_le_of_sq_le_sq_real (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      have hR0 : (R x - R x').ofForm 0 = -(4 / 5 : ℝ) * (x.ofForm 0 - x'.ofForm 0) := by
        simp [R]
        ring
      have hR1 : (R x - R x').ofForm 1 = 0 := by simp [R]
      rw [hnorm_slow_sq, hR0, hR1, mul_pow (4 / 5 : ℝ), hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 0 - x'.ofForm 0), sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
  let xEq₁ : WitnessAvgSlowSpace := ⟨![0, 0]⟩
  let xEq₂ : WitnessAvgSlowSpace := ⟨![0, 1]⟩
  have hxEq₁ : xEq₁ ∈ reducedFixedSet X R :=
    ⟨⟨by simp [xEq₁], by simp [xEq₁]⟩,
      WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr ⟨by simp [xEq₁, R], by simp [xEq₁, R]⟩)⟩
  have hxEq₂ : xEq₂ ∈ reducedFixedSet X R :=
    ⟨⟨by simp [xEq₂], by simp [xEq₂]⟩,
      WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr ⟨by simp [xEq₂, R], by simp [xEq₂, R]⟩)⟩
  have hxEq_ne : xEq₁ ≠ xEq₂ := fun heq ↦ by
    have h01 : (0 : ℝ) = 1 := congr_fun (congr_arg WithInnerForm.ofForm heq) 1
    norm_num at h01
  have hNotContr : ¬ ∃ cS : ℝ, ReducedContractive X R cS := fun ⟨cS, hContr⟩ ↦
    not_reducedContractive_of_nontrivial_reducedFixedSet hxEq₁ hxEq₂ hxEq_ne cS hContr
  have hAve : ReducedAveragedSubregular X R (16 / 25) (5 / 4) := by
    refine ReducedAveragedSubregular.of_norm_sub_le ⟨xEq₁, hxEq₁⟩
      (isClosed_reducedFixedSet_of_lipschitz hX_closed hLip.norm_reduced_sub_le)
      (by constructor <;> norm_num) (by norm_num) (fun x _ x' _ ↦ ?_) (fun x hx ↦ ?_)
    · refine nonneg_le_of_sq_le_sq_real (norm_nonneg _) ?_
      have hG0 : ((x + (1 / (16 / 25 : ℝ)) • R x) -
          (x' + (1 / (16 / 25 : ℝ)) • R x')).ofForm 0 =
          -(1 / 4 : ℝ) * (x.ofForm 0 - x'.ofForm 0) := by
        simp [R]
        dsimp [Matrix.vecHead]
        ring
      have hG1 : ((x + (1 / (16 / 25 : ℝ)) • R x) -
          (x' + (1 / (16 / 25 : ℝ)) • R x')).ofForm 1 = x.ofForm 1 - x'.ofForm 1 := by
        simp [R]
        dsimp [Matrix.vecHead, Matrix.vecTail]
      rw [hnorm_slow_sq, hG0, hG1, hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 0 - x'.ofForm 0), sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
    · let proj : WitnessAvgSlowSpace := ⟨![0, x.ofForm 1]⟩
      have hproj_mem : proj ∈ reducedFixedSet X R :=
        ⟨⟨le_rfl, hx.2⟩,
          WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr
            ⟨by simp [proj, R], by simp [proj, R]⟩)⟩
      have hdiff_eq : x - proj = -((5 / 4 : ℝ) • R x) :=
        WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr
          ⟨by simp [proj, R]; ring, by simp [proj, R]⟩)
      calc Metric.infDist x (reducedFixedSet X R)
          ≤ dist x proj := Metric.infDist_le_dist_of_mem hproj_mem
        _ = (5 / 4 : ℝ) * ‖R x‖ := by
            rw [dist_eq_norm, hdiff_eq, norm_neg, norm_smul]
            norm_num
  have hcS_val : averagedContractionMargin (16 / 25) (5 / 4) = 1 / 5 := by
    rw [averagedContractionMargin_def]
    have hrad : (1 : ℝ) - (1 - 16 / 25) / ((16 / 25) * (5 / 4) ^ 2) = (4 / 5) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    norm_num
  have hδ_mem : (1 / 10 : ℝ) ∈
      Ioo 0 (min (timescaleBound (averagedContractionMargin (16 / 25) (5 / 4))
        (1 / 2) 1 (1 / 2) (4 / 5)) 1) := by
    rw [hcS_val, timescaleBound_def]
    constructor <;> norm_num
  have hXne : X.Nonempty := ⟨0, le_rfl, le_rfl⟩
  have hX_ne_univ : X ≠ univ := fun huniv ↦ by
    have hneg : (0 : ℝ) ≤ -1 := ((huniv ▸ trivial : (⟨![-1, 0]⟩ : WitnessAvgSlowSpace) ∈ X)).1
    norm_num at hneg
  have hZne : Z.Nonempty := ⟨0, by simp [Z]⟩
  have hZeq_nonsingleton : ∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂ := fun x _ ↦
    ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl, WithLp.toLp 2 ![x.ofForm 0, 1], rfl, fun heq ↦ by
      have h01 : (0 : ℝ) = 1 := congr_fun (congr_arg WithLp.ofLp heq) 1
      norm_num at h01⟩
  exact ⟨WitnessAvgSlowSpace, WitnessAvgFastSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, X, Z, S, F, Zeq, R,
    1, 1 / 2, 1 / 2, 4 / 5, 16 / 25, 5 / 4, 1 / 10,
    hXne, hX_ne_univ, hZne, hZeq_nonsingleton, ⟨xEq₁, hxEq₁, xEq₂, hxEq₂, hxEq_ne⟩,
    hNotContr, hInv, hFix, hPara, hRed, hLip, hAve, hδ_mem⟩

end NonContractiveWitness

end Papers.arxiv_2608_02443
