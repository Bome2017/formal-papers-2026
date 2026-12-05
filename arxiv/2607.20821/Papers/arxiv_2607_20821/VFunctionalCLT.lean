module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Papers.arxiv_2607_20821.VFunctionalDerivative

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.Probability.Cdf

/-!
# V-Statistic Central Limit Theorem and Stieltjes Covariance Identity

Formalizes kernel symmetrization, the deterministic $O(n^{-1})$ coupling bound between empirical
$V$-statistics and complete ordered $U$-statistics, the unconditional univariate central limit
theorem for bounded measurable $V$-statistics under product laws $F^{\otimes n}$, and the Stieltjes
double-integral representation of the asymptotic variance via Brownian bridge covariances for
`arXiv:2607.20821v1`, inside `namespace Papers.arxiv_2607_20821`.

## Main declarations

- `Papers.arxiv_2607_20821.symmetrizeKernel`,
  `Papers.arxiv_2607_20821.isSymmetricKernel_symmetrizeKernel`,
  `Papers.arxiv_2607_20821.vFunctional_symmetrizeKernel`,
  `Papers.arxiv_2607_20821.empVFunctional_symmetrizeKernel`,
  `Papers.arxiv_2607_20821.sum_vMarginalKernel_eq_mul_symmetrizeKernel`,
  `Papers.arxiv_2607_20821.mul_sq_variance_uStatProj1_symmetrizeKernel`: permutation
  symmetrization of $m$-ary kernels, invariance of $V$-functionals and empirical $V$-statistics,
  marginal averaging, and covariance decomposition of the Hájek projection variance.
- `Papers.arxiv_2607_20821.abs_empVFunctional_sub_orderedUStatistic_symmetrizeKernel_le`,
  `Papers.arxiv_2607_20821.abs_sqrt_mul_empVFunctional_sub_orderedUStatistic_le`: deterministic
  $O(n^{-1})$ and $O(n^{-1/2})$ bounds coupling empirical $V$-statistics to `orderedUStatistic`.
- `Papers.arxiv_2607_20821.tendstoInDistribution_empVFunctional`: unconditional central limit
  theorem for $\sqrt{n}(V_g(F_n) - V_g(F))$ under $F^{\otimes n}$ for bounded measurable kernels.
- `Papers.arxiv_2607_20821.brownianBridgeCov`,
  `Papers.arxiv_2607_20821.leftBrownianBridgeCov`,
  `Papers.arxiv_2607_20821.stieltjes_double_integral_brownianBridgeCov_swap`,
  `Papers.arxiv_2607_20821.covariance_bv_eq_stieltjes_leftBrownianBridgeCov`,
  `Papers.arxiv_2607_20821.asymptoticVariance_eq_stieltjes_leftBrownianBridgeCov`,
  `Papers.arxiv_2607_20821.asymptoticVariance_eq_stieltjes_brownianBridgeCov`,
  `Papers.arxiv_2607_20821.asymptoticVariance_eq_stieltjes_brownianBridgeCov_of_continuous`:
  Fubini symmetry and Stieltjes double-integral representations of the asymptotic variance.
- `Papers.arxiv_2607_20821.unitAddKernel`, `Papers.arxiv_2607_20821.unitAddMarginalBV`,
  `Papers.arxiv_2607_20821.exists_vFunctional_clt_positive_stieltjes_witness`,
  `Papers.arxiv_2607_20821.exists_stieltjes_brownianBridgeCov_ne_variance_of_shared_atom`:
  concrete degree-$2$ non-vacuity witness on `unitUniformMeasure` with variance $1 / 3 > 0$, and
  shared-atom discrepancy witness.

## Source correspondence

Corresponds to Appendix E of
`ball_codifference.tex`:
- `\label{eq:Vg}`: `symmetrizeKernel`, `isSymmetricKernel_symmetrizeKernel`,
  `measurable_symmetrizeKernel`, `abs_symmetrizeKernel_le`, `vFunctional_symmetrizeKernel`,
  `empVFunctional_symmetrizeKernel`, `sum_vMarginalKernel_eq_mul_symmetrizeKernel`,
  `mul_uStatProj1_symmetrizeKernel`, `mul_sq_variance_uStatProj1_symmetrizeKernel`.
- `\label{prop:vg_derivative}` Part (b) ($V$-statistic asymptotic normality for general measurable
  $\alpha$, including $\mathbb{R}^q$):
  `abs_empVFunctional_sub_orderedUStatistic_symmetrizeKernel_le`,
  `abs_sqrt_mul_empVFunctional_sub_orderedUStatistic_le`,
  `tendstoInDistribution_empVFunctional`.
- `\label{prop:vg_derivative}` Part (b) (Gaussian-process Stieltjes variance formula, $q = 1$):
  `brownianBridgeCov`, `leftBrownianBridgeCov`,
  `stieltjes_double_integral_brownianBridgeCov_swap`,
  `covariance_bv_eq_stieltjes_leftBrownianBridgeCov`,
  `covariance_bv_eq_stieltjes_brownianBridgeCov_of_noAtoms`,
  `covariance_bv_eq_stieltjes_brownianBridgeCov_of_continuous`,
  `asymptoticVariance_eq_stieltjes_leftBrownianBridgeCov`,
  `asymptoticVariance_eq_stieltjes_brownianBridgeCov`,
  `asymptoticVariance_eq_stieltjes_brownianBridgeCov_of_continuous`,
  `unitAddKernel`, `unitAddMarginalBV`,
  `exists_vFunctional_clt_positive_stieltjes_witness`,
  `exists_stieltjes_brownianBridgeCov_ne_variance_of_shared_atom`.

## Formalization Notes

In Appendix E, `\label{prop:vg_derivative}` derives asymptotic normality
via the functional delta method from `\label{eq:vg_derivative}`, whose literal sup-norm hypothesis
is refuted in `Papers/arxiv_2607_20821/VFunctionalDerivative.lean`. For i.i.d. sampling under
$F^{\otimes n}$, asymptotic normality holds unconditionally for every bounded measurable kernel on
an arbitrary measurable space $\alpha$ by symmetrization and $O(n^{-1})$ coupling to Hoeffding's
$U$-statistic central limit theorem (`tendstoInDistribution_empVFunctional`). Moreover, because
`\label{eq:vg_derivative}` integrates left limits $v(x-)$, for general probability measures $F$ on
$\mathbb{R}$ ($q = 1$) and right-continuous bounded-variation marginals $g_{i, F}$ sharing an atom
(`exists_stieltjes_brownianBridgeCov_ne_variance_of_shared_atom`), the exact Stieltjes kernel is
`leftBrownianBridgeCov`; when $F$ is atomless (consistent with continuous Brownian bridge limits
$B^\circ \in \mathbb{C}^1$ in `\label{ass:vg}`(v)) or each $g_{i, F}$ is continuous, it coincides
with `brownianBridgeCov`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Kernel Symmetrization and Marginal Averaging -/

section KernelSymmetrization

/-- Coordinate-permutation symmetrization
$\bar{g}(x) = (m!)^{-1} \sum_{\sigma \in S_m} g(x \circ \sigma)$ of an $m$-ary real kernel
$g : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$. -/
noncomputable def symmetrizeKernel {α : Type*} {m : ℕ} (g : (Fin m → α) → ℝ) :
    (Fin m → α) → ℝ :=
  fun x ↦ (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), g (x ∘ σ)

/-- Defining formula for `symmetrizeKernel`. -/
lemma symmetrizeKernel_def {α : Type*} {m : ℕ} (g : (Fin m → α) → ℝ) (x : Fin m → α) :
    symmetrizeKernel g x = (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), g (x ∘ σ) := rfl

@[simp]
lemma symmetrizeKernel_const {α : Type*} {m : ℕ} (c : ℝ) :
    symmetrizeKernel (fun _ : Fin m → α ↦ c) = fun _ ↦ c := by
  ext x
  rw [symmetrizeKernel_def, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- For every kernel `g`, `symmetrizeKernel g` satisfies `IsSymmetricKernel`. -/
theorem isSymmetricKernel_symmetrizeKernel {α : Type*} {m : ℕ} (g : (Fin m → α) → ℝ) :
    IsSymmetricKernel (symmetrizeKernel g) := fun e y ↦ by
  rw [symmetrizeKernel_def, symmetrizeKernel_def]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun τ ↦ g (y ∘ τ))

/-- If `g` is already symmetric, `symmetrizeKernel g` equals `g`. -/
theorem symmetrizeKernel_eq_self_of_isSymmetricKernel {α : Type*} {m : ℕ}
    {g : (Fin m → α) → ℝ} (hg : IsSymmetricKernel g) :
    symmetrizeKernel g = g := by
  ext x
  rw [symmetrizeKernel_def, Finset.sum_congr rfl fun σ _ ↦ hg σ x, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- Measurability of `symmetrizeKernel g` for measurable `g`. -/
theorem measurable_symmetrizeKernel {α : Type*} [MeasurableSpace α] {m : ℕ}
    {g : (Fin m → α) → ℝ} (hg : Measurable g) :
    Measurable (symmetrizeKernel g) :=
  measurable_const.mul <| Finset.measurable_fun_sum Finset.univ fun σ _ ↦
    hg.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))

/-- Pointwise bound `|symmetrizeKernel g x| ≤ M` inherited from `∀ y, |g y| ≤ M`. -/
theorem abs_symmetrizeKernel_le {α : Type*} {m : ℕ} {g : (Fin m → α) → ℝ} {M : ℝ}
    (hg_bd : ∀ y, |g y| ≤ M) (x : Fin m → α) :
    |symmetrizeKernel g x| ≤ M := by
  have hfac_nn : 0 ≤ ((m.factorial : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [symmetrizeKernel_def, abs_mul, abs_of_nonneg hfac_nn]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs
    (fun σ : Equiv.Perm (Fin m) ↦ g (x ∘ σ)) Finset.univ).trans
    (Finset.sum_le_sum fun σ _ ↦ hg_bd (x ∘ σ))) hfac_nn).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

private lemma measurePreserving_comp_perm {α : Type*} [MeasurableSpace α] {m : ℕ}
    (F : Measure α) [SigmaFinite F] (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → α ↦ x ∘ σ)
      (Measure.pi fun _ : Fin m ↦ F) (Measure.pi fun _ : Fin m ↦ F) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin m ↦ F) σ.symm
  have hfun : (fun x : Fin m → α ↦ x ∘ σ) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ α) σ.symm : (Fin m → α) → Fin m → α) := by
    ext x i
    change x (σ i) = Equiv.piCongrLeft (fun _ : Fin m ↦ α) σ.symm x i
    rw [Equiv.piCongrLeft_apply_eq_cast]; simp
  rwa [← hfun] at hmp

/-- Symmetrizing an integrable kernel leaves `vFunctional` unchanged. -/
theorem vFunctional_symmetrizeKernel {α : Type*} [MeasurableSpace α] {m : ℕ}
    {g : (Fin m → α) → ℝ} {F : Measure α} [SigmaFinite F]
    (hg : Integrable g (Measure.pi fun _ : Fin m ↦ F)) :
    vFunctional m (symmetrizeKernel g) F = vFunctional m g F := by
  let π : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ F
  have hmp (σ : Equiv.Perm (Fin m)) := measurePreserving_comp_perm F σ
  have hint (σ : Equiv.Perm (Fin m)) : Integrable (fun x : Fin m → α ↦ g (x ∘ σ)) π :=
    (hmp σ).integrable_comp_of_integrable hg
  have heq (σ : Equiv.Perm (Fin m)) : ∫ x, g (x ∘ σ) ∂π = ∫ x, g x ∂π := by
    rw [← integral_map (hmp σ).measurable.aemeasurable
      ((hmp σ).map_eq.symm ▸ hg.aestronglyMeasurable), (hmp σ).map_eq]
  rw [vFunctional_def, vFunctional_def]
  simp only [symmetrizeKernel_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint σ]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) _

/-- Symmetrizing any kernel leaves `empVFunctional` unchanged on every finite sample. -/
@[simp]
theorem empVFunctional_symmetrizeKernel {α : Type*} (m n : ℕ) (g : (Fin m → α) → ℝ)
    (x : Fin n → α) :
    empVFunctional m n (symmetrizeKernel g) x = empVFunctional m n g x := by
  rw [empVFunctional_def, empVFunctional_def]
  simp only [symmetrizeKernel_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (σ : Equiv.Perm (Fin m)) :
      ∑ ι : Fin m → Fin n, g ((x ∘ ι) ∘ σ) = ∑ ι : Fin m → Fin n, g (x ∘ ι) :=
    Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) (fun ι ↦ g (x ∘ ι))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm_ne]

/-- Marginal averaging identity: for `m ≥ 1` (`[NeZero m]`), summing the $m$ coordinate marginal
kernels `vMarginalKernel m g F i x` equals `m * vMarginalKernel m (symmetrizeKernel g) F 0 x`. -/
theorem sum_vMarginalKernel_eq_mul_symmetrizeKernel {α : Type*} [MeasurableSpace α] {m : ℕ}
    [NeZero m] {g : (Fin m → α) → ℝ} {F : Measure α} [IsProbabilityMeasure F]
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) (x : α) :
    ∑ i : Fin m, vMarginalKernel m g F i x =
      (m : ℝ) * vMarginalKernel m (symmetrizeKernel g) F 0 x := by
  let π : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ F
  have hupd_comp (σ : Equiv.Perm (Fin m)) (y : Fin m → α) :
      Function.update y 0 x ∘ σ = Function.update (y ∘ σ) (σ.symm 0) x := by
    ext j; dsimp only [Function.comp_apply]
    by_cases hj : j = σ.symm 0
    · subst hj; simp
    · have hne : σ j ≠ 0 := fun h ↦ hj (by simpa using congrArg σ.symm h)
      simp [hj, hne]
  have hint_σ (σ : Equiv.Perm (Fin m)) :
      Integrable (fun y : Fin m → α ↦ g (Function.update y 0 x ∘ σ)) π := by
    have hm : Measurable (fun y : Fin m → α ↦ g (Function.update y 0 x ∘ σ)) :=
      hg.comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : σ j = 0
        · simp only [Function.comp_apply, hj, Function.update_self]; exact measurable_const
        · simp only [Function.comp_apply, Function.update_of_ne hj]; exact measurable_pi_apply _)
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bd _)
  have hval_σ (σ : Equiv.Perm (Fin m)) :
      ∫ y, g (Function.update y 0 x ∘ σ) ∂π = vMarginalKernel m g F (σ.symm 0) x := by
    simp_rw [hupd_comp σ]
    have hmp := measurePreserving_comp_perm F σ
    have hm_t : Measurable (fun z : Fin m → α ↦ g (Function.update z (σ.symm 0) x)) :=
      hg.comp (measurable_pi_iff.mpr fun j ↦ by
        classical
        by_cases hj : j = σ.symm 0
        · subst hj; simp only [Function.update_self]; exact measurable_const
        · simp only [Function.update_of_ne hj]; exact measurable_pi_apply j)
    dsimp only [π]
    rw [vMarginalKernel_def]
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_t.aestronglyMeasurable)).symm
  rw [vMarginalKernel_def]
  simp only [symmetrizeKernel_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ]
  simp_rw [hval_σ]
  have hsymm_sum : ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ.symm 0) x =
      ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ 0) x :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ ↦ vMarginalKernel m g F (σ 0) x)
  rw [hsymm_sum]
  have hswap (i : Fin m) : ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ i) x =
      ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ 0) x := by
    refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i))
      (fun τ ↦ vMarginalKernel m g F (τ i) x)).symm.trans ?_
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Equiv.Perm.mul_apply]
  have hdouble : (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ 0) x =
      (m.factorial : ℝ) * ∑ i : Fin m, vMarginalKernel m g F i x := by
    calc (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ 0) x
        = ∑ i : Fin m, ∑ σ : Equiv.Perm (Fin m), vMarginalKernel m g F (σ i) x := by
          simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ i : Fin m, vMarginalKernel m g F (σ i) x := Finset.sum_comm
      _ = ∑ _ : Equiv.Perm (Fin m), ∑ i : Fin m, vMarginalKernel m g F i x :=
          Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ (fun i ↦ vMarginalKernel m g F i x)
      _ = (m.factorial : ℝ) * ∑ i : Fin m, vMarginalKernel m g F i x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (m : ℝ), mul_assoc, hdouble,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- First-order projection of `symmetrizeKernel g` scaled by `r + 1` equals the sum of centered
marginal kernels `∑ i, (vMarginalKernel (r + 1) g F i x - vFunctional (r + 1) g F)`. -/
theorem mul_uStatProj1_symmetrizeKernel {α : Type*} [MeasurableSpace α] {r : ℕ}
    {g : (Fin (r + 1) → α) → ℝ} {F : Measure α} [IsProbabilityMeasure F]
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) (x : α) :
    ((r + 1 : ℝ) * uStatProj1 F (symmetrizeKernel g) x) =
      ∑ i : Fin (r + 1), (vMarginalKernel (r + 1) g F i x - vFunctional (r + 1) g F) := by
  have hg_int : Integrable g (Measure.pi fun _ : Fin (r + 1) ↦ F) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y)
  rw [uStatProj1_def, ← vMarginalKernel_def, uStatMean_def, ← vFunctional_def,
    vFunctional_symmetrizeKernel hg_int, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_vMarginalKernel_eq_mul_symmetrizeKernel hg hg_bd x, Nat.cast_add, Nat.cast_one]

/-- The asymptotic variance `(r + 1)^2 * Var[uStatProj1 F (symmetrizeKernel g); F]` equals the
double sum of pairwise marginal covariances `∑ i, ∑ j, cov[g_{i, F}, g_{j, F}; F]`. -/
theorem mul_sq_variance_uStatProj1_symmetrizeKernel {α : Type*} [MeasurableSpace α] {r : ℕ}
    {g : (Fin (r + 1) → α) → ℝ} {F : Measure α} [IsProbabilityMeasure F]
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) :
    ((r + 1 : ℝ) ^ 2) * Var[uStatProj1 F (symmetrizeKernel g); F] =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        cov[vMarginalKernel (r + 1) g F i, vMarginalKernel (r + 1) g F j; F] := by
  have hmem_i (i : Fin (r + 1)) : MemLp (vMarginalKernel (r + 1) g F i) 2 F :=
    MemLp.of_bound (measurable_vMarginalKernel F hg i).aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_vMarginalKernel_le hg hg_bd i x)
  have hsum_mem : MemLp (fun x ↦ ∑ i : Fin (r + 1), vMarginalKernel (r + 1) g F i x) 2 F :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem_i i
  rw [← variance_const_mul (r + 1 : ℝ) (uStatProj1 F (symmetrizeKernel g)) F,
    show (fun x ↦ (r + 1 : ℝ) * uStatProj1 F (symmetrizeKernel g) x) =
      fun x ↦ (∑ i : Fin (r + 1), vMarginalKernel (r + 1) g F i x) -
        ((r + 1 : ℝ) * vFunctional (r + 1) g F) from funext fun x ↦ by
      rw [mul_uStatProj1_symmetrizeKernel hg hg_bd x, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one],
    variance_sub_const hsum_mem.aestronglyMeasurable,
    variance_fun_sum (X := fun i x ↦ vMarginalKernel (r + 1) g F i x) hmem_i]

end KernelSymmetrization

/-! ### 2. Deterministic $O(n^{-1})$ $U$-vs-$V$ Coupling Bound -/

section UVStatisticCoupling

private lemma pow_le_descFactorial_add_sq_mul_pow (n r : ℕ) :
    n ^ (r + 1) ≤ n.descFactorial (r + 1) + (r + 1) ^ 2 * n ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hsplit : n * n.descFactorial (k + 1) ≤
        n.descFactorial (k + 2) + (k + 1) * n ^ (k + 1) := by
      rw [Nat.descFactorial_succ n (k + 1)]
      have hn_le : n ≤ (n - (k + 1)) + (k + 1) := by omega
      calc n * n.descFactorial (k + 1)
          ≤ ((n - (k + 1)) + (k + 1)) * n.descFactorial (k + 1) :=
            Nat.mul_le_mul_right _ hn_le
        _ = (n - (k + 1)) * n.descFactorial (k + 1) + (k + 1) * n.descFactorial (k + 1) :=
            Nat.add_mul _ _ _
        _ ≤ (n - (k + 1)) * n.descFactorial (k + 1) + (k + 1) * n ^ (k + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n (k + 1))) _
    have hcoef : (k + 1) + (k + 1) ^ 2 ≤ (k + 2) ^ 2 := by nlinarith
    calc n ^ (k + 2) = n * n ^ (k + 1) := by rw [pow_succ, mul_comm]
      _ ≤ n * (n.descFactorial (k + 1) + (k + 1) ^ 2 * n ^ k) := Nat.mul_le_mul_left n ih
      _ = n * n.descFactorial (k + 1) + (k + 1) ^ 2 * n ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ (n.descFactorial (k + 2) + (k + 1) * n ^ (k + 1)) + (k + 1) ^ 2 * n ^ (k + 1) :=
          Nat.add_le_add_right hsplit _
      _ = n.descFactorial (k + 2) + ((k + 1) + (k + 1) ^ 2) * n ^ (k + 1) := by ring
      _ ≤ n.descFactorial (k + 2) + (k + 2) ^ 2 * n ^ (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoef) _

/-- Deterministic $O(n^{-1})$ coupling bound between the empirical $V$-statistic and Hoeffding's
complete ordered $U$-statistic of `symmetrizeKernel g`: for $n \ge r + 1$ and $|g| \le M$,
$|V_g(F_n) - U_n(\bar{g})| \le 2 M (r + 1)^2 / n$. -/
theorem abs_empVFunctional_sub_orderedUStatistic_symmetrizeKernel_le {α : Type*} {r n : ℕ}
    (hrn : r + 1 ≤ n) {g : (Fin (r + 1) → α) → ℝ} {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (x : Fin n → α) :
    |empVFunctional (r + 1) n g x - orderedUStatistic (symmetrizeKernel g) x| ≤
      (2 * M * (r + 1 : ℝ) ^ 2) / (n : ℝ) := by
  classical
  let h := symmetrizeKernel g
  have hh_bd : ∀ y, |h y| ≤ M := abs_symmetrizeKernel_le hg_bd
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg_bd (x ∘ Fin.castLE hrn))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (r + 1) := pow_pos hn_pos (r + 1)
  let N : ℕ := Fintype.card (Fin (r + 1) ↪ Fin n)
  have hN_eq : N = n.descFactorial (r + 1) := by
    simp only [N, Fintype.card_embedding_eq, Fintype.card_fin]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN_eq ▸ Nat.descFactorial_pos.mpr hrn)
  let injSet : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter fun ι : Fin (r + 1) → Fin n ↦ Function.Injective ι
  let nonInj : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter fun ι : Fin (r + 1) → Fin n ↦ ¬Function.Injective ι
  have hinj_sum : ∑ ι ∈ injSet, h (x ∘ ι) = (N : ℝ) * orderedUStatistic h x := by
    have hbij : ∑ e : Fin (r + 1) ↪ Fin n, h (x ∘ e) = ∑ ι ∈ injSet, h (x ∘ ι) :=
      Finset.sum_bij (fun (e : Fin (r + 1) ↪ Fin n) _ ↦ (e : Fin (r + 1) → Fin n))
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩)
        (fun _ _ _ _ hEq ↦ DFunLike.coe_injective hEq)
        (fun ι hι ↦ ⟨⟨ι, (Finset.mem_filter.mp hι).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [orderedUStatistic_def, smul_eq_mul, ← hbij, mul_inv_cancel_left₀ hN_pos.ne']
  have hinj_card : injSet.card = N :=
    (Finset.card_bij (fun (e : Fin (r + 1) ↪ Fin n) _ ↦ (e : Fin (r + 1) → Fin n))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩)
      (fun _ _ _ _ hEq ↦ DFunLike.coe_injective hEq)
      (fun ι hι ↦ ⟨⟨ι, (Finset.mem_filter.mp hι).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
      (Finset.card_univ)
  have hcard_sum : injSet.card + nonInj.card = n ^ (r + 1) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (p := fun ι : Fin (r + 1) → Fin n ↦ Function.Injective ι)).trans Finset.card_univ
  have hnonInj_card : (nonInj.card : ℝ) = (n : ℝ) ^ (r + 1) - (N : ℝ) := by
    have h1 : (N : ℝ) + (nonInj.card : ℝ) = (n : ℝ) ^ (r + 1) := by
      rw [← hinj_card]; exact_mod_cast hcard_sum
    linarith
  have hU_le : |orderedUStatistic h x| ≤ M := by
    rw [orderedUStatistic_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs
      (fun e : Fin (r + 1) ↪ Fin n ↦ h (x ∘ e)) Finset.univ).trans
      (Finset.sum_le_sum fun e _ ↦ hh_bd (x ∘ e))) (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  have hnonInj_le : |∑ ι ∈ nonInj, h (x ∘ ι)| ≤ ((n : ℝ) ^ (r + 1) - (N : ℝ)) * M :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ι _ ↦ hh_bd (x ∘ ι))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hnonInj_card])
  have hdecomp : empVFunctional (r + 1) n h x - orderedUStatistic h x =
      (((N : ℝ) - (n : ℝ) ^ (r + 1)) / (n : ℝ) ^ (r + 1)) * orderedUStatistic h x +
        ((n : ℝ) ^ (r + 1))⁻¹ * ∑ ι ∈ nonInj, h (x ∘ ι) := by
    rw [empVFunctional_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ι : Fin (r + 1) → Fin n ↦ Function.Injective ι)]
    change ((n : ℝ) ^ (r + 1))⁻¹ * (∑ ι ∈ injSet, h (x ∘ ι) + ∑ ι ∈ nonInj, h (x ∘ ι)) -
        orderedUStatistic h x = _
    rw [hinj_sum]; field_simp [hpow_pos.ne']; ring
  have hN_le_pow : (N : ℝ) ≤ (n : ℝ) ^ (r + 1) := by
    rw [hN_eq]; exact_mod_cast Nat.descFactorial_le_pow n (r + 1)
  have hratio_le : ((n : ℝ) ^ (r + 1) - (N : ℝ)) / (n : ℝ) ^ (r + 1) ≤
      (r + 1 : ℝ) ^ 2 / (n : ℝ) := by
    have hnat : (n : ℝ) ^ (r + 1) ≤ (N : ℝ) + (r + 1 : ℝ) ^ 2 * (n : ℝ) ^ r := by
      rw [hN_eq]
      have hp := pow_le_descFactorial_add_sq_mul_pow n r
      have hp' : ((n ^ (r + 1) : ℕ) : ℝ) ≤
          ((n.descFactorial (r + 1) + (r + 1) ^ 2 * n ^ r : ℕ) : ℝ) := Nat.cast_le.mpr hp
      push_cast at hp'; exact hp'
    rw [div_le_div_iff₀ hpow_pos hn_pos]
    have hsub : (n : ℝ) ^ (r + 1) - (N : ℝ) ≤ (r + 1 : ℝ) ^ 2 * (n : ℝ) ^ r := by linarith
    refine (mul_le_mul_of_nonneg_right hsub hn_pos.le).trans_eq ?_
    rw [pow_succ (n : ℝ) r]; ring
  rw [← empVFunctional_symmetrizeKernel (r + 1) n g x]
  change |empVFunctional (r + 1) n h x - orderedUStatistic h x| ≤ _
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  have ht1 : |(((N : ℝ) - (n : ℝ) ^ (r + 1)) / (n : ℝ) ^ (r + 1)) * orderedUStatistic h x| ≤
      (((n : ℝ) ^ (r + 1) - (N : ℝ)) / (n : ℝ) ^ (r + 1)) * M := by
    rw [abs_mul, abs_div, abs_of_pos hpow_pos,
      show |(N : ℝ) - (n : ℝ) ^ (r + 1)| = (n : ℝ) ^ (r + 1) - (N : ℝ) by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hN_le_pow)]]
    exact mul_le_mul_of_nonneg_left hU_le (div_nonneg (sub_nonneg.mpr hN_le_pow) hpow_pos.le)
  have ht2 : |((n : ℝ) ^ (r + 1))⁻¹ * ∑ ι ∈ nonInj, h (x ∘ ι)| ≤
      (((n : ℝ) ^ (r + 1) - (N : ℝ)) / (n : ℝ) ^ (r + 1)) * M := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpow_pos)]
    exact (mul_le_mul_of_nonneg_left hnonInj_le (inv_nonneg.mpr hpow_pos.le)).trans_eq
      (by field_simp [hpow_pos.ne'])
  calc |(((N : ℝ) - (n : ℝ) ^ (r + 1)) / (n : ℝ) ^ (r + 1)) * orderedUStatistic h x| +
        |((n : ℝ) ^ (r + 1))⁻¹ * ∑ ι ∈ nonInj, h (x ∘ ι)|
      ≤ 2 * M * (((n : ℝ) ^ (r + 1) - (N : ℝ)) / (n : ℝ) ^ (r + 1)) := by linarith
    _ ≤ 2 * M * ((r + 1 : ℝ) ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = (2 * M * (r + 1 : ℝ) ^ 2) / (n : ℝ) := by ring

/-- Scaled $O(n^{-1/2})$ coupling bound: for $n \ge r + 1$ and $|g| \le M$,
$\sqrt{n} |V_g(F_n) - U_n(\bar{g})| \le 2 M (r + 1)^2 / \sqrt{n}$. -/
theorem abs_sqrt_mul_empVFunctional_sub_orderedUStatistic_le {α : Type*} {r n : ℕ}
    (hrn : r + 1 ≤ n) {g : (Fin (r + 1) → α) → ℝ} {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (x : Fin n → α) :
    |√(n : ℝ) * (empVFunctional (r + 1) n g x - orderedUStatistic (symmetrizeKernel g) x)| ≤
      (2 * M * (r + 1 : ℝ) ^ 2) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [abs_mul, abs_of_pos hsqrt_pos]
  refine (mul_le_mul_of_nonneg_left
    (abs_empVFunctional_sub_orderedUStatistic_symmetrizeKernel_le hrn hg_bd x)
    hsqrt_pos.le).trans_eq ?_
  field_simp [hn_pos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hn_pos.le]; ring

end UVStatisticCoupling

/-! ### 3. Unconditional $V$-Statistic Central Limit Theorem -/

section VStatisticCLT

/-- **Unconditional $V$-statistic central limit theorem**: for any probability measure $F$ on a
measurable space $\alpha$ and any bounded measurable kernel
$g : (\mathrm{Fin}\,(r + 1) \to \alpha) \to \mathbb{R}$ ($|g| \le M$),
$\sqrt{n}(V_g(F_n) - V_g(F))$ converges in distribution under $F^{\otimes n}$ to
$\mathcal{N}(0, (r + 1)^2 \mathrm{Var}_F(g_1(\bar{g})))$ (including the degenerate zero-variance
case). -/
theorem tendstoInDistribution_empVFunctional {α : Type*} [MeasurableSpace α] {r : ℕ}
    (F : Measure α) [IsProbabilityMeasure F] {g : (Fin (r + 1) → α) → ℝ}
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦
        √(n : ℝ) * (empVFunctional (r + 1) n g x - vFunctional (r + 1) g F))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ F)
      (gaussianReal 0 (NNReal.mk (((r + 1 : ℝ) ^ 2) * Var[uStatProj1 F (symmetrizeKernel g); F])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)))) := by
  have hne : Nonempty α := nonempty_of_isProbabilityMeasure F
  obtain ⟨a₀⟩ := hne
  let h := symmetrizeKernel g
  have hh_meas : Measurable h := measurable_symmetrizeKernel hg
  have hh_bd : ∀ y, |h y| ≤ M := abs_symmetrizeKernel_le hg_bd
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ F) :=
    MemLp.of_bound hh_meas.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hh_bd y)
  have hg_int : Integrable g (Measure.pi fun _ : Fin (r + 1) ↦ F) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y)
  have hmean_eq : vFunctional (r + 1) g F = uStatMean F h :=
    (vFunctional_symmetrizeKernel hg_int).symm
  have hclt_U := tendstoInDistribution_orderedUStatistic F (isSymmetricKernel_symmetrizeKernel g)
    hh2
  have hae_V (n : ℕ) : AEMeasurable
      (fun x : Fin n → α ↦ √(n : ℝ) * (empVFunctional (r + 1) n g x - vFunctional (r + 1) g F))
      (Measure.pi fun _ : Fin n ↦ F) :=
    (measurable_const.mul ((measurable_const.mul
      (Finset.measurable_fun_sum Finset.univ fun ι _ ↦
        hg.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)))).sub
      measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_U hae_V fun ε hε ↦ ?_
  let C : ℝ := 2 * M * (r + 1 : ℝ) ^ 2
  have hrate : Tendsto (fun n : ℕ ↦ C / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1), hrate.eventually (gt_mem_nhds hε)] with n hrn hnε
  rw [Set.eq_empty_of_forall_notMem (s := {x : Fin n → α | _}) fun x hx ↦ ?_, measureReal_empty]
  simp only [Set.mem_ofPred_eq, Real.dist_eq, hmean_eq] at hx
  rw [show √(n : ℝ) * (empVFunctional (r + 1) n g x - uStatMean F h) -
        √(n : ℝ) * (orderedUStatistic h x - uStatMean F h) =
      √(n : ℝ) * (empVFunctional (r + 1) n g x - orderedUStatistic h x) by ring] at hx
  exact not_lt_of_ge hx ((abs_sqrt_mul_empVFunctional_sub_orderedUStatistic_le hrn hg_bd x).trans_lt
    hnε)

end VStatisticCLT

/-! ### 4. Stieltjes Double-Integral Variance Identity (`α := ℝ`) -/

section StieltjesVariance

/-- Brownian bridge covariance kernel
$\Gamma_F(x, y) = F((-\infty, \min(x, y)]) - F((-\infty, x]) F((-\infty, y])$ of a real Borel
measure $F$. -/
noncomputable def brownianBridgeCov (F : Measure ℝ) (x y : ℝ) : ℝ :=
  F.real (Set.Iic (min x y)) - F.real (Set.Iic x) * F.real (Set.Iic y)

/-- Defining formula for `brownianBridgeCov`. -/
lemma brownianBridgeCov_def (F : Measure ℝ) (x y : ℝ) :
    brownianBridgeCov F x y =
      F.real (Set.Iic (min x y)) - F.real (Set.Iic x) * F.real (Set.Iic y) := rfl

/-- Symmetry of `brownianBridgeCov`. -/
theorem brownianBridgeCov_symm (F : Measure ℝ) (x y : ℝ) :
    brownianBridgeCov F x y = brownianBridgeCov F y x := by
  rw [brownianBridgeCov_def, brownianBridgeCov_def, min_comm, mul_comm]

/-- Representation of `brownianBridgeCov` in terms of `ProbabilityTheory.cdf`
when `F` is a Borel probability measure on `ℝ`. -/
theorem brownianBridgeCov_eq_cdf (F : Measure ℝ) [IsProbabilityMeasure F] (x y : ℝ) :
    brownianBridgeCov F x y = cdf F (min x y) - cdf F x * cdf F y := by
  simp only [brownianBridgeCov_def, cdf_eq_real]

/-- Left-limit Brownian bridge covariance kernel
$\Gamma_{F, -}(x, y) = F((-\infty, \min(x, y))) - F((-\infty, x)) F((-\infty, y))$, governing the
exact Stieltjes integration-by-parts variance when $F$ and right-continuous integrators may share
atoms. -/
noncomputable def leftBrownianBridgeCov (F : Measure ℝ) (x y : ℝ) : ℝ :=
  F.real (Set.Iio (min x y)) - F.real (Set.Iio x) * F.real (Set.Iio y)

/-- Defining formula for `leftBrownianBridgeCov`. -/
lemma leftBrownianBridgeCov_def (F : Measure ℝ) (x y : ℝ) :
    leftBrownianBridgeCov F x y =
      F.real (Set.Iio (min x y)) - F.real (Set.Iio x) * F.real (Set.Iio y) := rfl

/-- Symmetry of `leftBrownianBridgeCov`. -/
theorem leftBrownianBridgeCov_symm (F : Measure ℝ) (x y : ℝ) :
    leftBrownianBridgeCov F x y = leftBrownianBridgeCov F y x := by
  rw [leftBrownianBridgeCov_def, leftBrownianBridgeCov_def, min_comm, mul_comm]

private lemma measureReal_Iio_eq_Iic_of_singleton_zero {F : Measure ℝ} [IsFiniteMeasure F]
    {z : ℝ} (hz : F {z} = 0) :
    F.real (Set.Iio z) = F.real (Set.Iic z) := by
  have hunion : Set.Iic z = Set.Iio z ∪ {z} := Set.Iio_union_right.symm
  have hdisj : Disjoint (Set.Iio z) {z} := Set.disjoint_singleton_right.mpr (lt_irrefl z)
  rw [hunion, measureReal_union hdisj (measurableSet_singleton z), measureReal_def (s := {z}), hz,
    ENNReal.toReal_zero, add_zero]

/-- When `F` is atomless (`[NullSingletonClass F]`), `leftBrownianBridgeCov F` coincides
identically with `brownianBridgeCov F`. -/
@[simp]
theorem leftBrownianBridgeCov_eq_brownianBridgeCov (F : Measure ℝ) [IsFiniteMeasure F]
    [NullSingletonClass F] (x y : ℝ) :
    leftBrownianBridgeCov F x y = brownianBridgeCov F x y := by
  rw [leftBrownianBridgeCov_def, brownianBridgeCov_def,
    measureReal_Iio_eq_Iic_of_singleton_zero (measure_singleton _),
    measureReal_Iio_eq_Iic_of_singleton_zero (measure_singleton _),
    measureReal_Iio_eq_Iic_of_singleton_zero (measure_singleton _)]

private lemma measurable_uncurry_brownianBridgeCov (F : Measure ℝ) [IsFiniteMeasure F] :
    Measurable (uncurry (brownianBridgeCov F)) := by
  have hm : Measurable (fun z : ℝ ↦ F.real (Set.Iic z)) :=
    Monotone.measurable fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  exact (hm.comp (measurable_fst.min measurable_snd)).sub
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

private lemma measurable_uncurry_leftBrownianBridgeCov (F : Measure ℝ) [IsFiniteMeasure F] :
    Measurable (uncurry (leftBrownianBridgeCov F)) := by
  have hm : Measurable (fun z : ℝ ↦ F.real (Set.Iio z)) :=
    Monotone.measurable fun _ _ hxy ↦ measureReal_mono (Set.Iio_subset_Iio hxy)
  exact (hm.comp (measurable_fst.min measurable_snd)).sub
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

private lemma abs_brownianBridgeCov_le (F : Measure ℝ) [IsFiniteMeasure F] (x y : ℝ) :
    |brownianBridgeCov F x y| ≤ F.real Set.univ + (F.real Set.univ) ^ 2 := by
  rw [brownianBridgeCov_def]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
  · rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg, sq]
    exact mul_le_mul (measureReal_mono (Set.subset_univ _)) (measureReal_mono (Set.subset_univ _))
      measureReal_nonneg measureReal_nonneg

/-- Fubini symmetry of the Stieltjes double integral of `brownianBridgeCov F` against any two real
signed measures `σ, τ : SignedMeasure ℝ`. -/
theorem stieltjes_double_integral_brownianBridgeCov_swap (F : Measure ℝ) [IsFiniteMeasure F]
    (σ τ : SignedMeasure ℝ) :
    ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y ∂[ContinuousLinearMap.mul ℝ ℝ; τ])
      ∂[ContinuousLinearMap.mul ℝ ℝ; σ] =
    ∫ᵛ y, (∫ᵛ x, brownianBridgeCov F x y ∂[ContinuousLinearMap.mul ℝ ℝ; σ])
      ∂[ContinuousLinearMap.mul ℝ ℝ; τ] := by
  have hint : Integrable (uncurry (brownianBridgeCov F)) (σ.variation.prod τ.variation) :=
    Integrable.of_bound (measurable_uncurry_brownianBridgeCov F).aestronglyMeasurable
      (F.real Set.univ + (F.real Set.univ) ^ 2) (ae_of_all _ fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using abs_brownianBridgeCov_le F p.1 p.2)
  exact MeasureTheory.VectorMeasure.integral_integral_swap hint fun x y z ↦ by
    simp [mul_assoc, mul_comm y z]

private lemma leftLim_measureReal_Iic_sub_local (νp νm : Measure ℝ) [IsFiniteMeasure νp]
    [IsFiniteMeasure νm] (x : ℝ) :
    Function.leftLim (fun y : ℝ ↦ νp.real (Set.Iic y) - νm.real (Set.Iic y)) x =
      νp.real (Set.Iio x) - νm.real (Set.Iio x) := by
  have hl (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Tendsto (fun y : ℝ ↦ μ.real (Set.Iic y)) (𝓝[<] x) (𝓝 (μ.real (Set.Iio x))) := by
    by_cases hμ : μ = 0
    · subst hμ; simp only [measureReal_zero, Pi.zero_apply]; exact tendsto_const_nhds
    · let P : Measure ℝ := (μ Set.univ)⁻¹ • μ
      have hprob : IsProbabilityMeasure P := ⟨by
        dsimp [P]; rw [smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ Set.univ)]⟩
      have hP (s : Set ℝ) : μ.real s = μ.real Set.univ * P.real s := by
        rw [show P.real s = (((μ Set.univ)⁻¹ • μ) s).toReal from rfl, smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def,
          mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr
            ⟨Measure.measure_univ_ne_zero.mpr hμ, measure_ne_top μ Set.univ⟩)]
      have h1 : Tendsto (cdf P) (𝓝[<] x) (𝓝 (P.real (Set.Iio x))) := by
        simpa only [Measure.leftLim_cdf] using (monotone_cdf P).tendsto_leftLim x
      rw [hP (Set.Iio x)]
      exact (tendsto_const_nhds.mul h1).congr fun y ↦ by rw [cdf_eq_real, ← hP]
  exact leftLim_eq_of_tendsto ((hl νp).sub (hl νm))

private instance isFiniteMeasure_ofReal_smul_local (c : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

/-- **Exact Stieltjes covariance identity** for right-continuous globally bounded-variation
functions $\varphi, \psi \in BV(\mathbb{R})$ under any Borel probability measure $F$ on
$\mathbb{R}$: $\mathrm{Cov}_F(\varphi, \psi)$ equals the `leftBrownianBridgeCov` Stieltjes double
integral. -/
theorem covariance_bv_eq_stieltjes_leftBrownianBridgeCov (F : Measure ℝ) [IsProbabilityMeasure F]
    (φ ψ : BoundedVariationFun ℝ ℝ)
    (hφ_rc : ∀ x, ContinuousWithinAt φ (Set.Ici x) x)
    (hψ_rc : ∀ x, ContinuousWithinAt ψ (Set.Ici x) x) :
    cov[⇑φ, ⇑ψ; F] =
      ∫ᵛ x, (∫ᵛ y, leftBrownianBridgeCov F x y
        ∂[ContinuousLinearMap.mul ℝ ℝ; ψ.boundedVariationOn.vectorMeasure])
        ∂[ContinuousLinearMap.mul ℝ ℝ; φ.boundedVariationOn.vectorMeasure] := by
  have hφ_meas : Measurable (⇑φ) := φ.boundedVariationOn.measurable
  have hψ_meas : Measurable (⇑ψ) := ψ.boundedVariationOn.measurable
  have hφ_int : Integrable (⇑φ) F := Integrable.of_bound hφ_meas.aestronglyMeasurable φ.supNorm
    (ae_of_all _ fun u ↦ φ.norm_apply_le_supNorm u)
  have hψ_int : Integrable (⇑ψ) F := Integrable.of_bound hψ_meas.aestronglyMeasurable ψ.supNorm
    (ae_of_all _ fun u ↦ ψ.norm_apply_le_supNorm u)
  have hφ_mem : MemLp (⇑φ) 2 F := MemLp.of_bound hφ_meas.aestronglyMeasurable φ.supNorm
    (ae_of_all _ fun u ↦ φ.norm_apply_le_supNorm u)
  have hψ_mem : MemLp (⇑ψ) 2 F := MemLp.of_bound hψ_meas.aestronglyMeasurable ψ.supNorm
    (ae_of_all _ fun u ↦ ψ.norm_apply_le_supNorm u)
  let ψPos : ℝ → ℝ := fun u ↦ ψ u + ψ.supNorm
  have hψPos_nn (u : ℝ) : 0 ≤ ψPos u := by
    have hb := abs_le.mp (Real.norm_eq_abs (ψ u) ▸ ψ.norm_apply_le_supNorm u)
    dsimp [ψPos]; linarith
  have hψPos_meas : Measurable ψPos := hψ_meas.add measurable_const
  have hψPos_int : Integrable ψPos F := hψ_int.add (integrable_const _)
  let Mψ : ℝ := ∫ u, ψPos u ∂F
  have hMψ_nn : 0 ≤ Mψ := integral_nonneg hψPos_nn
  let νp : Measure ℝ := F.withDensity (fun u ↦ ENNReal.ofReal (ψPos u))
  let νm : Measure ℝ := ENNReal.ofReal Mψ • F
  have hνp_fin : IsFiniteMeasure νp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hψPos_int (ae_of_all _ hψPos_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hνp_real {s : Set ℝ} (hs : MeasurableSet s) : νp.real s = ∫ u in s, ψPos u ∂F := by
    rw [measureReal_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hψPos_int.integrableOn (ae_of_all _ hψPos_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun u _ ↦ hψPos_nn u)]
  have hνm_real (s : Set ℝ) : νm.real s = Mψ * F.real s := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hMψ_nn, ← measureReal_def]
  have hmass : νp.real Set.univ = νm.real Set.univ := by
    rw [hνp_real MeasurableSet.univ, Measure.restrict_univ, hνm_real, probReal_univ, mul_one]
  have hp_int : ∫ u, φ u ∂νp = ∫ u, φ u * ψ u ∂F + ψ.supNorm * ∫ u, φ u ∂F := by
    dsimp only [νp]
    rw [integral_withDensity_eq_integral_toReal_smul hψPos_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hψPos_nn _), smul_eq_mul]
    have hφψ_int : Integrable (fun u ↦ φ u * ψ u) F := hφ_mem.integrable_mul hψ_mem
    rw [show (fun u ↦ ψPos u * φ u) = fun u ↦ φ u * ψ u + ψ.supNorm * φ u from
        funext fun u ↦ by dsimp [ψPos]; ring,
      integral_add hφψ_int (hφ_int.const_mul _), integral_const_mul]
  have hm_int : ∫ u, φ u ∂νm = (∫ v, ψ v ∂F + ψ.supNorm) * ∫ u, φ u ∂F := by
    dsimp only [νm]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hMψ_nn, smul_eq_mul]
    congr 1
    rw [show Mψ = ∫ v, (ψ v + ψ.supNorm) ∂F from rfl, integral_add hψ_int (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hcov_sub : cov[⇑φ, ⇑ψ; F] = ∫ u, φ u * ψ u ∂F - (∫ u, φ u ∂F) * (∫ v, ψ v ∂F) := by
    have hφψ_int : Integrable (fun u ↦ φ u * ψ u) F := hφ_mem.integrable_mul hψ_mem
    have hlin_int : Integrable (fun u ↦ (∫ b, ψ b ∂F) * φ u + (∫ a, φ a ∂F) * ψ u) F :=
      (hφ_int.const_mul _).add (hψ_int.const_mul _)
    have hsub_int : Integrable (fun u ↦ (∫ b, ψ b ∂F) * φ u + (∫ a, φ a ∂F) * ψ u -
        (∫ a, φ a ∂F) * (∫ b, ψ b ∂F)) F := hlin_int.sub (integrable_const _)
    rw [covariance]
    simp_rw [show ∀ u, (φ u - ∫ a, φ a ∂F) * (ψ u - ∫ b, ψ b ∂F) =
        φ u * ψ u - ((∫ b, ψ b ∂F) * φ u + (∫ a, φ a ∂F) * ψ u -
          (∫ a, φ a ∂F) * (∫ b, ψ b ∂F)) from fun _ ↦ by ring]
    rw [integral_sub hφψ_int hsub_int, integral_sub hlin_int (integrable_const _),
      integral_add (hφ_int.const_mul _) (hψ_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hcov_eq : cov[⇑φ, ⇑ψ; F] = ∫ u, φ u ∂νp - ∫ u, φ u ∂νm := by
    rw [hp_int, hm_int, hcov_sub]; ring
  have hinner_eq (x : ℝ) :
      Function.leftLim (fun y : ℝ ↦ νp.real (Set.Iic y) - νm.real (Set.Iic y)) x =
        (-1 : ℝ) * ∫ᵛ y, leftBrownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; ψ.boundedVariationOn.vectorMeasure] := by
    let κp : Measure ℝ := F.restrict (Set.Iio x)
    let κm : Measure ℝ := ENNReal.ofReal (F.real (Set.Iio x)) • F
    have hκ_mass : κp.real Set.univ = κm.real Set.univ := by
      dsimp only [κp, κm]
      rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        measureReal_def (μ := ENNReal.ofReal (F.real (Set.Iio x)) • F), smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg, measure_univ,
        ENNReal.toReal_one, mul_one]
    have hdiff_ψ : νp.real (Set.Iio x) - νm.real (Set.Iio x) =
        ∫ u, ψ u ∂κp - ∫ u, ψ u ∂κm := by
      rw [hνp_real measurableSet_Iio, hνm_real]
      have h1 : ∫ u, ψPos u ∂κp = ∫ u, ψ u ∂κp + ψ.supNorm * F.real (Set.Iio x) := by
        dsimp only [κp]
        rw [show ψPos = fun u ↦ ψ u + ψ.supNorm from rfl,
          integral_add hψ_int.integrableOn (integrable_const _), integral_const,
          measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_comm]
      have h2 : Mψ * F.real (Set.Iio x) = ∫ u, ψ u ∂κm + ψ.supNorm * F.real (Set.Iio x) := by
        dsimp only [κm]
        rw [integral_smul_measure, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul,
          show Mψ = ∫ u, (ψ u + ψ.supNorm) ∂F from rfl,
          integral_add hψ_int (integrable_const _), integral_const, probReal_univ, one_smul]
        ring
      change ∫ u, ψPos u ∂κp - Mψ * F.real (Set.Iio x) = _
      linarith
    rw [leftLim_measureReal_Iic_sub_local, hdiff_ψ,
      integral_sub_eq_neg_integral_leftLim_vectorMeasure κp κm hκ_mass ψ hψ_rc, neg_eq_neg_one_mul]
    congr 1
    refine MeasureTheory.VectorMeasure.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    rw [leftLim_measureReal_Iic_sub_local]
    dsimp only [κp, κm]
    rw [measureReal_restrict_apply measurableSet_Iio,
      show Set.Iio y ∩ Set.Iio x = Set.Iio (min x y) by
        ext t; simp [lt_min_iff, and_comm],
      measureReal_def (μ := ENNReal.ofReal (F.real (Set.Iio x)) • F), smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg, ← measureReal_def,
      leftBrownianBridgeCov_def]
  rw [hcov_eq, integral_sub_eq_neg_integral_leftLim_vectorMeasure νp νm hmass φ hφ_rc]
  simp_rw [hinner_eq]
  rw [MeasureTheory.VectorMeasure.integral_const_mul]; ring

/-- When `F` is atomless (`[NullSingletonClass F]`), the covariance of right-continuous
$\varphi, \psi \in BV(\mathbb{R})$ equals the `brownianBridgeCov` Stieltjes double integral. -/
theorem covariance_bv_eq_stieltjes_brownianBridgeCov_of_noAtoms (F : Measure ℝ)
    [IsProbabilityMeasure F] [NullSingletonClass F] (φ ψ : BoundedVariationFun ℝ ℝ)
    (hφ_rc : ∀ x, ContinuousWithinAt φ (Set.Ici x) x)
    (hψ_rc : ∀ x, ContinuousWithinAt ψ (Set.Ici x) x) :
    cov[⇑φ, ⇑ψ; F] =
      ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
        ∂[ContinuousLinearMap.mul ℝ ℝ; ψ.boundedVariationOn.vectorMeasure])
        ∂[ContinuousLinearMap.mul ℝ ℝ; φ.boundedVariationOn.vectorMeasure] := by
  rw [covariance_bv_eq_stieltjes_leftBrownianBridgeCov F φ ψ hφ_rc hψ_rc]
  simp_rw [leftBrownianBridgeCov_eq_brownianBridgeCov F]

/-- When $\varphi, \psi \in BV(\mathbb{R})$ are continuous, $\mathrm{Cov}_F(\varphi, \psi)$ equals
the `brownianBridgeCov` Stieltjes double integral for **every** Borel probability measure $F$ on
$\mathbb{R}$ (including measures with atoms). -/
theorem covariance_bv_eq_stieltjes_brownianBridgeCov_of_continuous (F : Measure ℝ)
    [IsProbabilityMeasure F] (φ ψ : BoundedVariationFun ℝ ℝ)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ) :
    cov[⇑φ, ⇑ψ; F] =
      ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
        ∂[ContinuousLinearMap.mul ℝ ℝ; ψ.boundedVariationOn.vectorMeasure])
        ∂[ContinuousLinearMap.mul ℝ ℝ; φ.boundedVariationOn.vectorMeasure] := by
  let μφ := φ.boundedVariationOn.vectorMeasure
  let μψ := ψ.boundedVariationOn.vectorMeasure
  have hns_φ : NullSingletonClass μφ.variation :=
    φ.boundedVariationOn.nullSingletonClass_variation_vectorMeasure hφ_cont
  have hns_ψ : NullSingletonClass μψ.variation :=
    ψ.boundedVariationOn.nullSingletonClass_variation_vectorMeasure hψ_cont
  have hcdf_eq {z : ℝ} (hz : ContinuousAt (cdf F) z) : F.real (Set.Iio z) = F.real (Set.Iic z) := by
    have hl : Tendsto (cdf F) (𝓝[<] z) (𝓝 (F.real (Set.Iio z))) := by
      simpa only [Measure.leftLim_cdf] using (monotone_cdf F).tendsto_leftLim z
    exact tendsto_nhds_unique hl (cdf_eq_real F z ▸ hz.tendsto.mono_left nhdsWithin_le_nhds)
  have hae_φ : ∀ᵐ x ∂μφ.variation, ContinuousAt (cdf F) x :=
    ((monotone_cdf F).countable_not_continuousAt.ae_notMem μφ.variation).mono
      fun _ hx ↦ not_not.mp hx
  have hae_ψ : ∀ᵐ y ∂μψ.variation, ContinuousAt (cdf F) y :=
    ((monotone_cdf F).countable_not_continuousAt.ae_notMem μψ.variation).mono
      fun _ hy ↦ not_not.mp hy
  rw [covariance_bv_eq_stieltjes_leftBrownianBridgeCov F φ ψ
    (fun x ↦ hφ_cont.continuousWithinAt) (fun x ↦ hψ_cont.continuousWithinAt)]
  refine MeasureTheory.VectorMeasure.integral_congr_ae (hae_φ.mono fun x hx ↦ ?_)
  refine MeasureTheory.VectorMeasure.integral_congr_ae (hae_ψ.mono fun y hy ↦ ?_)
  have hmin : ContinuousAt (cdf F) (min x y) := by
    rcases min_choice x y with hEq | hEq <;> rwa [hEq]
  rw [leftBrownianBridgeCov_def, brownianBridgeCov_def, hcdf_eq hmin, hcdf_eq hx, hcdf_eq hy]

/-- **Stieltjes double-integral variance identity (general right-continuous BV marginals)**: for any
Borel probability measure $F$ on $\mathbb{R}$, bounded measurable kernel $g$, and right-continuous
marginals $G : \mathrm{Fin}\,(r + 1) \to \mathrm{BoundedVariationFun}\,\mathbb{R}\,\mathbb{R}$ with
$g_{i, F} = G_i$, the variance equals the `leftBrownianBridgeCov` Stieltjes double sum. -/
theorem asymptoticVariance_eq_stieltjes_leftBrownianBridgeCov {r : ℕ} {g : (Fin (r + 1) → ℝ) → ℝ}
    {F : Measure ℝ} [IsProbabilityMeasure F] (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (G : Fin (r + 1) → BoundedVariationFun ℝ ℝ)
    (hG_rc : ∀ i x, ContinuousWithinAt (G i) (Set.Ici x) x)
    (hG_eq : ∀ i x, vMarginalKernel (r + 1) g F i x = G i x) :
    ((r + 1 : ℝ) ^ 2) * Var[uStatProj1 F (symmetrizeKernel g); F] =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ∫ᵛ x, (∫ᵛ y, leftBrownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G i).boundedVariationOn.vectorMeasure] := by
  rw [mul_sq_variance_uStatProj1_symmetrizeKernel hg hg_bd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show vMarginalKernel (r + 1) g F i = ⇑(G i) from funext (hG_eq i),
    show vMarginalKernel (r + 1) g F j = ⇑(G j) from funext (hG_eq j)]
  exact covariance_bv_eq_stieltjes_leftBrownianBridgeCov F (G i) (G j) (hG_rc i) (hG_rc j)

/-- **Stieltjes double-integral variance identity (atomless $F$, right-continuous BV marginals)**:
when $F$ is atomless (`[NullSingletonClass F]`) and each $G_i$ is right-continuous,
$(r + 1)^2 \mathrm{Var}_F(g_1(\bar{g}))$ equals the `brownianBridgeCov` Stieltjes double sum. -/
theorem asymptoticVariance_eq_stieltjes_brownianBridgeCov {r : ℕ} {g : (Fin (r + 1) → ℝ) → ℝ}
    {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (G : Fin (r + 1) → BoundedVariationFun ℝ ℝ)
    (hG_rc : ∀ i x, ContinuousWithinAt (G i) (Set.Ici x) x)
    (hG_eq : ∀ i x, vMarginalKernel (r + 1) g F i x = G i x) :
    ((r + 1 : ℝ) ^ 2) * Var[uStatProj1 F (symmetrizeKernel g); F] =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G i).boundedVariationOn.vectorMeasure] := by
  rw [asymptoticVariance_eq_stieltjes_leftBrownianBridgeCov hg hg_bd G hG_rc hG_eq]
  simp_rw [leftBrownianBridgeCov_eq_brownianBridgeCov F]

/-- **Stieltjes double-integral variance identity (continuous BV marginals, arbitrary $F$)**: when
each marginal $G_i$ is continuous on $\mathbb{R}$, $(r + 1)^2 \mathrm{Var}_F(g_1(\bar{g}))$ equals
the `brownianBridgeCov` Stieltjes double sum for **every** Borel probability measure $F$. -/
theorem asymptoticVariance_eq_stieltjes_brownianBridgeCov_of_continuous {r : ℕ}
    {g : (Fin (r + 1) → ℝ) → ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (G : Fin (r + 1) → BoundedVariationFun ℝ ℝ) (hG_cont : ∀ i, Continuous (G i))
    (hG_eq : ∀ i x, vMarginalKernel (r + 1) g F i x = G i x) :
    ((r + 1 : ℝ) ^ 2) * Var[uStatProj1 F (symmetrizeKernel g); F] =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G i).boundedVariationOn.vectorMeasure] := by
  rw [mul_sq_variance_uStatProj1_symmetrizeKernel hg hg_bd]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show vMarginalKernel (r + 1) g F i = ⇑(G i) from funext (hG_eq i),
    show vMarginalKernel (r + 1) g F j = ⇑(G j) from funext (hG_eq j)]
  exact covariance_bv_eq_stieltjes_brownianBridgeCov_of_continuous F (G i) (G j)
    (hG_cont i) (hG_cont j)

end StieltjesVariance

/-! ### 5. Non-Vacuity and Shared-Atom Sharpness Witnesses (`m = 2`) -/

section Witnesses

/-- Clamped coordinate-sum kernel $g(y) = F_{[0, 1]}(y_0) + F_{[0, 1]}(y_1)$ on
$\mathrm{Fin}\,2 \to \mathbb{R}$, agreeing with $y_0 + y_1$ on $[0, 1]^2$ while remaining globally
bounded ($|g| \le 2$) on $\mathbb{R}^2$. -/
noncomputable def unitAddKernel (y : Fin 2 → ℝ) : ℝ :=
  unitUniformMeasure.real (Set.Iic (y 0)) + unitUniformMeasure.real (Set.Iic (y 1))

/-- Defining formula for `unitAddKernel`. -/
lemma unitAddKernel_def (y : Fin 2 → ℝ) :
    unitAddKernel y =
      unitUniformMeasure.real (Set.Iic (y 0)) + unitUniformMeasure.real (Set.Iic (y 1)) := rfl

/-- Bundled globally bounded-variation marginal family $G_i(x) = F_{[0, 1]}(x) + 1 / 2$ of
`unitAddKernel` under `unitUniformMeasure`. -/
noncomputable def unitAddMarginalBV : Fin 2 → BoundedVariationFun ℝ ℝ :=
  fun _ ↦ ⟨fun x ↦ unitUniformMeasure.real (Set.Iic x),
    boundedVariationOn_measureReal_Iic unitUniformMeasure⟩ + BoundedVariationFun.const (1 / 2)

/-- Defining formula for `unitAddMarginalBV`. -/
lemma unitAddMarginalBV_apply (i : Fin 2) (x : ℝ) :
    unitAddMarginalBV i x = unitUniformMeasure.real (Set.Iic x) + 1 / 2 := rfl

private lemma integral_measureReal_Iic_unitUniform :
    ∫ t : ℝ, unitUniformMeasure.real (Set.Iic t) ∂unitUniformMeasure = 1 / 2 := by
  have hae : ∀ᵐ t ∂unitUniformMeasure, unitUniformMeasure.real (Set.Iic t) = t :=
    ae_mem_Icc_unitUniformMeasure.mono fun t ht ↦ measureReal_Iic_unitUniformMeasure_of_mem_Icc ht
  rw [integral_congr_ae hae, integral_unitUniformMeasure, integral_id]; norm_num

private lemma vMarginalKernel_unitAddKernel (i : Fin 2) (x : ℝ) :
    vMarginalKernel 2 unitAddKernel unitUniformMeasure i x = unitAddMarginalBV i x := by
  have hm : Measurable (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) :=
    (boundedVariationOn_measureReal_Iic unitUniformMeasure).measurable
  have hint : Integrable (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) unitUniformMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  rw [vMarginalKernel_def, unitAddMarginalBV_apply]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simp_rw [show ∀ y : Fin 2 → ℝ, unitAddKernel (Function.update y 0 x) =
        unitUniformMeasure.real (Set.Iic x) + unitUniformMeasure.real (Set.Iic (y 1)) from
      fun y ↦ by rw [unitAddKernel_def, Function.update_self, Function.update_of_ne (by decide)]]
    rw [integral_add (integrable_const _)
        (integrable_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1) hint),
      integral_const, probReal_univ, one_smul,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1) hm.aestronglyMeasurable,
      integral_measureReal_Iic_unitUniform]
  · simp_rw [show ∀ y : Fin 2 → ℝ, unitAddKernel (Function.update y 1 x) =
        unitUniformMeasure.real (Set.Iic (y 0)) + unitUniformMeasure.real (Set.Iic x) from
      fun y ↦ by rw [unitAddKernel_def, Function.update_self, Function.update_of_ne (by decide)]]
    rw [integral_add (integrable_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 0) hint)
        (integrable_const _),
      integral_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 0) hm.aestronglyMeasurable,
      integral_measureReal_Iic_unitUniform, integral_const, probReal_univ, one_smul, add_comm]

/-- Active degree-$2$ non-vacuity witness on `unitUniformMeasure`: `unitAddKernel` is bounded and
measurable, its marginals `unitAddMarginalBV` are continuous elements of
`BoundedVariationFun ℝ ℝ`, both the projection variance and the Stieltjes double integral equal
$1 / 3 > 0$, and $\sqrt{n}(V_g(F_n) - 1)$ converges in distribution to $\mathcal{N}(0, 1 / 3)$. -/
theorem exists_vFunctional_clt_positive_stieltjes_witness :
    Measurable unitAddKernel ∧
      (∀ y, |unitAddKernel y| ≤ 2) ∧
      (∀ i, Continuous (unitAddMarginalBV i)) ∧
      (∀ i x, vMarginalKernel 2 unitAddKernel unitUniformMeasure i x = unitAddMarginalBV i x) ∧
      (4 : ℝ) *
        Var[uStatProj1 unitUniformMeasure (symmetrizeKernel unitAddKernel); unitUniformMeasure] =
          1 / 3 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov unitUniformMeasure x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (unitAddMarginalBV j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ;
            (unitAddMarginalBV i).boundedVariationOn.vectorMeasure]) = 1 / 3 ∧
      TendstoInDistribution
        (fun (n : ℕ) (x : Fin n → ℝ) ↦
          √(n : ℝ) * (empVFunctional 2 n unitAddKernel x - 1))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ unitUniformMeasure)
        (gaussianReal 0 (NNReal.mk (1 / 3) (by positivity))) := by
  have hm_clamp : Measurable (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) :=
    (boundedVariationOn_measureReal_Iic unitUniformMeasure).measurable
  have hc_clamp : Continuous (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) := by
    rw [show (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) = cdf unitUniformMeasure from
      funext fun t ↦ (cdf_eq_real _ _).symm]
    exact Measure.continuous_cdf_of_noAtoms unitUniformMeasure
  have hg_meas : Measurable unitAddKernel :=
    (hm_clamp.comp (measurable_pi_apply 0)).add (hm_clamp.comp (measurable_pi_apply 1))
  have hg_bd (y : Fin 2 → ℝ) : |unitAddKernel y| ≤ 2 := by
    rw [unitAddKernel_def]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    linarith [measureReal_le_one (μ := unitUniformMeasure) (s := Set.Iic (y 0)),
      measureReal_le_one (μ := unitUniformMeasure) (s := Set.Iic (y 1))]
  have hG_cont (i : Fin 2) : Continuous (unitAddMarginalBV i) := by
    rw [show ⇑(unitAddMarginalBV i) = fun x ↦ unitUniformMeasure.real (Set.Iic x) + 1 / 2 from
      funext (unitAddMarginalBV_apply i)]
    exact hc_clamp.add continuous_const
  have hv_val : vFunctional 2 unitAddKernel unitUniformMeasure = 1 := by
    rw [← integral_vMarginalKernel_self hg_meas hg_bd (0 : Fin 2)]
    simp_rw [vMarginalKernel_unitAddKernel 0, unitAddMarginalBV_apply]
    have hint : Integrable (fun t : ℝ ↦ unitUniformMeasure.real (Set.Iic t)) unitUniformMeasure :=
      Integrable.of_bound hm_clamp.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_add hint (integrable_const _), integral_measureReal_Iic_unitUniform,
      integral_const, probReal_univ, one_smul]; norm_num
  have hsym : symmetrizeKernel unitAddKernel = unitAddKernel :=
    symmetrizeKernel_eq_self_of_isSymmetricKernel fun e y ↦ by
      have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
      rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;>
        simp_all [unitAddKernel_def, add_comm]
  have hvar : (4 : ℝ) *
      Var[uStatProj1 unitUniformMeasure (symmetrizeKernel unitAddKernel); unitUniformMeasure] =
        1 / 3 := by
    have hh2 : MemLp (symmetrizeKernel unitAddKernel) 2
        (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) :=
      MemLp.of_bound (measurable_symmetrizeKernel hg_meas).aestronglyMeasurable 2
        (ae_of_all _ fun y ↦ by
          simpa [Real.norm_eq_abs] using abs_symmetrizeKernel_le hg_bd y)
    have hproj_ae : ∀ᵐ x ∂unitUniformMeasure,
        uStatProj1 unitUniformMeasure (symmetrizeKernel unitAddKernel) x = x - 1 / 2 :=
      ae_mem_Icc_unitUniformMeasure.mono fun x hx ↦ by
        rw [hsym, uStatProj1_def, ← vMarginalKernel_def, vMarginalKernel_unitAddKernel 0 x,
          unitAddMarginalBV_apply, uStatMean_def, ← vFunctional_def, hv_val,
          measureReal_Iic_unitUniformMeasure_of_mem_Icc hx]; ring
    rw [variance_uStatProj1_eq_integral_sq unitUniformMeasure hh2,
      integral_congr_ae (hproj_ae.mono fun x hx ↦ by rw [hx]),
      integral_unitUniformMeasure,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2), integral_pow]
    norm_num
  have hstieltjes :
      (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov unitUniformMeasure x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (unitAddMarginalBV j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ;
            (unitAddMarginalBV i).boundedVariationOn.vectorMeasure]) = 1 / 3 := by
    have hs := (asymptoticVariance_eq_stieltjes_brownianBridgeCov (r := 1)
      hg_meas hg_bd unitAddMarginalBV (fun i x ↦ (hG_cont i).continuousWithinAt)
      vMarginalKernel_unitAddKernel).symm
    norm_num at hs
    exact hs.trans hvar
  have hclt := tendstoInDistribution_empVFunctional (r := 1) unitUniformMeasure hg_meas hg_bd
  have hv_nn : NNReal.mk ((((1 : ℕ) : ℝ) + 1) ^ 2 *
      Var[uStatProj1 unitUniformMeasure (symmetrizeKernel unitAddKernel); unitUniformMeasure])
      (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) = NNReal.mk (1 / 3) (by positivity) := by
    refine NNReal.coe_injective ?_
    change (((1 : ℕ) : ℝ) + 1) ^ 2 *
      Var[uStatProj1 unitUniformMeasure (symmetrizeKernel unitAddKernel); unitUniformMeasure] =
        1 / 3
    rw [show (((1 : ℕ) : ℝ) + 1) ^ 2 = (4 : ℝ) by norm_num]
    exact hvar
  rw [hv_val, hv_nn] at hclt
  exact ⟨hg_meas, hg_bd, hG_cont, vMarginalKernel_unitAddKernel, hvar, hstieltjes, hclt⟩

/-- Shared-atom discrepancy witness: on $F = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ with the
bounded measurable kernel $g(y_0, y_1) = \mathbf{1}_{[0, \infty)}(y_0)$, all marginals are
right-continuous functions of globally bounded variation, the true asymptotic variance (and the
`leftBrownianBridgeCov` double integral) is $0$, whereas the unshifted `brownianBridgeCov`
Stieltjes double integral equals $1 / 4 \ne 0$. -/
theorem exists_stieltjes_brownianBridgeCov_ne_variance_of_shared_atom :
    ∃ (F : Measure ℝ) (_ : IsProbabilityMeasure F) (g : (Fin 2 → ℝ) → ℝ)
      (G : Fin 2 → BoundedVariationFun ℝ ℝ),
      Measurable g ∧ (∀ y, |g y| ≤ 1) ∧
      (∀ i x, ContinuousWithinAt (G i) (Set.Ici x) x) ∧
      (∀ i x, vMarginalKernel 2 g F i x = G i x) ∧
      (4 : ℝ) * Var[uStatProj1 F (symmetrizeKernel g); F] = 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G i).boundedVariationOn.vectorMeasure]) = 1 / 4 := by
  let F : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hF_prob : IsProbabilityMeasure F := ⟨by
    simp only [F, FunLike.coe_add, Pi.add_apply, smul_apply, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.inv_two_add_inv_two]⟩
  let stepFn : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hstep_bv : BoundedVariationOn stepFn Set.univ := by
    refine (Monotone.monotoneOn (fun a b hab ↦ ?_) Set.univ).boundedVariationOn
      (C := 1) fun x _ ↦ ?_
    · dsimp [stepFn]
      by_cases ha : (0 : ℝ) ≤ a
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ha),
          Set.indicator_of_mem (Set.mem_Ici.mpr (ha.trans hab))]
      · by_cases hb : (0 : ℝ) ≤ b
        · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr (not_le.mp ha)),
            Set.indicator_of_mem (Set.mem_Ici.mpr hb)]; norm_num
        · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr (not_le.mp ha)),
            Set.indicator_of_notMem (Set.notMem_Ici.mpr (not_le.mp hb))]
    · dsimp [stepFn]; by_cases hx : (0 : ℝ) ≤ x <;> simp [hx]
  let stepBV : BoundedVariationFun ℝ ℝ := ⟨stepFn, hstep_bv⟩
  have hstep_rc (x : ℝ) : ContinuousWithinAt stepBV (Set.Ici x) x := by
    change ContinuousWithinAt stepFn (Set.Ici x) x
    by_cases hx : (0 : ℝ) ≤ x
    · exact continuousWithinAt_const.congr
        (fun y hy ↦ Set.indicator_of_mem (Set.mem_Ici.mpr (hx.trans hy)) _)
        (Set.indicator_of_mem (Set.mem_Ici.mpr hx) _)
    · push Not at hx
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_
        (Set.indicator_of_notMem (Set.notMem_Ici.mpr hx) _)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
      exact Set.indicator_of_notMem (Set.notMem_Ici.mpr hy) _
  have hstep_vec : stepBV.boundedVariationOn.vectorMeasure =
      (Measure.dirac (0 : ℝ)).toSignedMeasure := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
    rw [BoundedVariationOn.vectorMeasure_Icc _ hab,
      Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
    have hr : Function.rightLim (⇑stepBV) b = stepBV b := (hstep_rc b).rightLim_eq
    have hl : Function.leftLim (⇑stepBV) a =
        (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) a := by
      by_cases ha : 0 < a
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ha)]
        refine leftLim_eq_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with y (hy : 0 < y)
        change (1 : ℝ) = stepFn y; dsimp only [stepFn]
        exact (Set.indicator_of_mem (Set.mem_Ici.mpr hy.le) (fun _ : ℝ ↦ (1 : ℝ))).symm
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp ha))]
        refine leftLim_eq_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < a)
        have hy0 : y < 0 := hy.trans_le (not_lt.mp ha)
        change (0 : ℝ) = stepFn y; dsimp only [stepFn]
        exact (Set.indicator_of_notMem (Set.notMem_Ici.mpr hy0) (fun _ : ℝ ↦ (1 : ℝ))).symm
    rw [hr, hl, measureReal_def, Measure.dirac_apply' _ measurableSet_Icc]
    change stepFn b - (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) a = _
    dsimp only [stepFn]
    by_cases ha0 : 0 < a
    · have hb0 : (0 : ℝ) ≤ b := ha0.le.trans hab
      have hnot : (0 : ℝ) ∉ Set.Icc a b := fun h ↦ not_lt_of_ge h.1 ha0
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hb0), Set.indicator_of_mem (Set.mem_Ioi.mpr ha0),
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero, sub_self]
    · by_cases hb0 : (0 : ℝ) ≤ b
      · have hmem : (0 : ℝ) ∈ Set.Icc a b := ⟨not_lt.mp ha0, hb0⟩
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hb0), Set.indicator_of_notMem ha0,
          Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one, sub_zero]
      · have hnot : (0 : ℝ) ∉ Set.Icc a b := fun h ↦ hb0 h.2
        rw [Set.indicator_of_notMem hb0, Set.indicator_of_notMem ha0,
          Set.indicator_of_notMem hnot, ENNReal.toReal_zero, sub_self]
  have hconst_vec : (BoundedVariationFun.const (1 : ℝ) :
      BoundedVariationFun ℝ ℝ).boundedVariationOn.vectorMeasure = 0 := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
    rw [BoundedVariationOn.vectorMeasure_Icc _ hab, zero_apply, BoundedVariationFun.coe_const,
      show Function.const ℝ (1 : ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      continuousWithinAt_const.rightLim_eq, leftLim_eq_of_tendsto tendsto_const_nhds, sub_self]
  have hint_zero_vec (f : ℝ → ℝ) :
      ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : SignedMeasure ℝ)] = 0 := by
    simpa only [zero_smul, zero_mul] using
      MeasureTheory.VectorMeasure.integral_smul_vectorMeasure_mul (0 : SignedMeasure ℝ) (0 : ℝ) f
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ stepBV (y 0)
  let G : Fin 2 → BoundedVariationFun ℝ ℝ :=
    fun i ↦ if i = 0 then stepBV else BoundedVariationFun.const 1
  have hg_meas : Measurable g := stepBV.boundedVariationOn.measurable.comp (measurable_pi_apply 0)
  have hg_bd (y : Fin 2 → ℝ) : |g y| ≤ 1 := by
    dsimp [g, stepBV, stepFn]; by_cases hy : 0 ≤ y 0 <;> simp [hy]
  have hF_step : ∫ t, stepBV t ∂F = 1 := by
    have hint_d0 : Integrable (⇑stepBV) ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac' stepBV.boundedVariationOn.measurable.stronglyMeasurable
        (by simp [stepBV, stepFn])).smul_measure (by simp)
    have hint_d1 : Integrable (⇑stepBV) ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac' stepBV.boundedVariationOn.measurable.stronglyMeasurable
        (by simp [stepBV, stepFn])).smul_measure (by simp)
    rw [integral_add_measure hint_d0 hint_d1, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ stepBV.boundedVariationOn.measurable.stronglyMeasurable,
      integral_dirac' _ _ stepBV.boundedVariationOn.measurable.stronglyMeasurable]
    simp [stepBV, stepFn, ENNReal.toReal_inv]; norm_num
  have hG_rc (i : Fin 2) (x : ℝ) : ContinuousWithinAt (G i) (Set.Ici x) x := by
    fin_cases i
    · simpa [G] using hstep_rc x
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, BoundedVariationFun.coe_const, G]
      exact continuousWithinAt_const
  have hG_eq (i : Fin 2) (x : ℝ) : vMarginalKernel 2 g F i x = G i x := by
    rw [vMarginalKernel_def]
    fin_cases i
    · simp [g, G, probReal_univ]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        BoundedVariationFun.const_apply, G]
      simp_rw [show ∀ y : Fin 2 → ℝ, g (Function.update y 1 x) = stepBV (y 0) from fun _ ↦ rfl]
      rw [integral_comp_eval (μ := fun _ : Fin 2 ↦ F) (i := 0)
        stepBV.boundedVariationOn.measurable.aestronglyMeasurable, hF_step]
  have hvar0 : (4 : ℝ) * Var[uStatProj1 F (symmetrizeKernel g); F] = 0 := by
    have hs := asymptoticVariance_eq_stieltjes_leftBrownianBridgeCov (r := 1)
      hg_meas hg_bd G hG_rc hG_eq
    norm_num at hs; rw [hs]
    have hF_Iio0 : F.real (Set.Iio (0 : ℝ)) = 0 := by
      simp [F, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, G, hconst_vec, hstep_vec, hint_zero_vec,
      integral_zero, add_zero, MeasureTheory.VectorMeasure.integral_mul_toSignedMeasure]
    have hinner_eq (x : ℝ) :
        ∫ y, leftBrownianBridgeCov F x y ∂Measure.dirac 0 = leftBrownianBridgeCov F x 0 :=
      integral_dirac' (fun y ↦ leftBrownianBridgeCov F x y) 0
        ((measurable_uncurry_leftBrownianBridgeCov F).comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hinner_eq]
    rw [integral_dirac' (fun x ↦ leftBrownianBridgeCov F x 0) 0
        ((measurable_uncurry_leftBrownianBridgeCov F).comp
          (measurable_id.prodMk measurable_const)).stronglyMeasurable,
      leftBrownianBridgeCov_def, min_self, hF_Iio0]; ring
  have hstieltjes_quarter :
      (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ᵛ x, (∫ᵛ y, brownianBridgeCov F x y
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G j).boundedVariationOn.vectorMeasure])
          ∂[ContinuousLinearMap.mul ℝ ℝ; (G i).boundedVariationOn.vectorMeasure]) = 1 / 4 := by
    have hF_Iic0 : F.real (Set.Iic (0 : ℝ)) = 1 / 2 := by
      simp [F, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, ENNReal.toReal_inv]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, G, hconst_vec, hstep_vec, hint_zero_vec,
      integral_zero, add_zero, MeasureTheory.VectorMeasure.integral_mul_toSignedMeasure]
    have hinner_eq (x : ℝ) :
        ∫ y, brownianBridgeCov F x y ∂Measure.dirac 0 = brownianBridgeCov F x 0 :=
      integral_dirac' (fun y ↦ brownianBridgeCov F x y) 0
        ((measurable_uncurry_brownianBridgeCov F).comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hinner_eq]
    rw [integral_dirac' (fun x ↦ brownianBridgeCov F x 0) 0
        ((measurable_uncurry_brownianBridgeCov F).comp
          (measurable_id.prodMk measurable_const)).stronglyMeasurable,
      brownianBridgeCov_def, min_self, hF_Iic0]; norm_num
  exact ⟨F, hF_prob, g, G, hg_meas, hg_bd, hG_rc, hG_eq, hvar0, hstieltjes_quarter⟩

end Witnesses

end Papers.arxiv_2607_20821
