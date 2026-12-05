module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_08089.AntitheticVariance
public import Papers.arxiv_2608_08089.JointNormalityRigidity

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Minimax Optimality of Jointly Normal Antithetic Randomization

Establishes the minimax optimality of the jointly normal antithetic randomization scheme among all
matrix-based antithetic randomization schemes over the class of weakly differentiable estimators
with unit expected squared Jacobian Frobenius norm, proved under standard Lean axioms:

1. **Unit-Jacobian estimator class and affine test estimator**: defines `unitJacobianEstimatorSet`
   (`𝒢 = { g | 𝔼[‖Dg(Y)‖_F²] = 1 }`) and the affine test estimator
   `minimaxTestEstimator b y = (√n)⁻¹ • y + b`, verifying weak differentiability, membership in
   `𝒢`, nondegeneracy `𝔼[‖g_⋆(Y) - Y‖²] > 0` for `b ≠ 0`, and the exact small-noise reducible
   variance evaluation `reducibleVarianceLimit_minimaxTestEstimator`.
2. **Worst-case reducible variance and boundedness**: defines `worstCaseReducibleVariance` as the
   supremum over `𝒢`, proving both nonemptiness and `BddAbove` for every matrix antithetic scheme
   via the Cauchy–Schwarz trace bound `|(H * D * H * Dᵀ).trace| ≤ frobeniusSq H * frobeniusSq D`.
3. **Minimax lower bound, attainment, and joint-normality characterization**: proves the sharp
   lower bound `8 σ⁴ / (K - 1) ≤ worstCaseReducibleVariance`, attainment whenever `(ω¹,…,ωᴷ)` is
   jointly Gaussian, and the iff characterization
   `worstCaseReducibleVariance = 8 σ⁴ / (K - 1) ↔ HasGaussianLaw (ω¹,…,ωᴷ)`.
4. **Minimax value over matrix antithetic schemes and Rademacher suboptimality**: proves that the
   infimum over all `K`-fold matrix antithetic schemes for arbitrary mean `μ` equals
   `8 σ⁴ / (K - 1)` (attained by the shifted jointly normal centering construction), whereas the
   balanced Rademacher scheme is strictly suboptimal for every even `K ≥ 4`.

## Main declarations

- **Estimator class & test estimator**: `unitJacobianEstimatorSet`,
  `unitJacobianEstimatorSet_def`, `mem_unitJacobianEstimatorSet_iff`,
  `integral_frobeniusSq_comp_eq`, `mem_unitJacobianEstimatorSet_iff_of_hasLaw`,
  `minimaxTestEstimator`, `minimaxTestEstimator_def`, `minimaxTestEstimator_apply`,
  `measurable_minimaxTestEstimator`, `isWeaklyDiffWithMoments_minimaxTestEstimator`,
  `minimaxTestEstimator_mem_unitJacobianEstimatorSet`, `minimaxTestEstimator_nondegen`,
  `exists_minimaxTestEstimator_nondegen`, `reducibleVarianceLimit_minimaxTestEstimator`.
- **Worst-case risk & completeness guards**: `worstCaseReducibleVariance`,
  `worstCaseReducibleVariance_def`, `worstCaseReducibleVariance_apply`,
  `nonempty_unitJacobianEstimatorSet`, `nonempty_reducibleVarianceLimit_image`,
  `bddAbove_reducibleVarianceLimit_image`.
- **Minimax bounds & attainment characterization**:
  `le_worstCaseReducibleVariance_matrixAntithetic`,
  `eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance`,
  `worstCaseReducibleVariance_eq_of_hasGaussianLaw`,
  `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw`,
  `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw_stacked`.
- **Shifted jointly normal attainment, scheme infimum & Rademacher comparison**:
  `jointNormalShiftedY`, `jointNormalShiftedY_def`, `jointNormalShiftedY_apply`,
  `measurable_jointNormalShiftedY`, `hasLaw_jointNormalShiftedY`,
  `isMatrixAntitheticScheme_jointNormalShifted`, `worstCaseReducibleVariance_jointNormalShifted`,
  `achievableAntitheticRisks`, `achievableAntitheticRisks_def`, `mem_achievableAntitheticRisks_iff`,
  `nonempty_achievableAntitheticRisks`, `bddBelow_achievableAntitheticRisks`,
  `sInf_achievableAntitheticRisks_eq`, `worstCaseReducibleVariance_rademacher_gt`,
  `worstCaseReducibleVariance_rademacher_two`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 4 and Appendix A.4:
  - Theorem 4.1 (, lines 439–452) and its proof (,
    lines 1161–1331): `unitJacobianEstimatorSet`, `minimaxTestEstimator`,
    `worstCaseReducibleVariance`, `le_worstCaseReducibleVariance_matrixAntithetic`,
    `eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance`,
    `worstCaseReducibleVariance_eq_of_hasGaussianLaw`,
    `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw`,
    `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw_stacked`,
    `achievableAntitheticRisks`, `sInf_achievableAntitheticRisks_eq`;
  - Comparison with Example 4.2:
    `worstCaseReducibleVariance_rademacher_gt`, `worstCaseReducibleVariance_rademacher_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Matrix MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_08089

/-! ### 1. Unit-Jacobian Estimator Class and Affine Test Estimator -/

section EstimatorClassAndTestFunction

/-- Class `𝒢` of weakly differentiable estimators `g` whose Jacobian `Dg` has unit expected
squared Frobenius norm under `N(μ, σ² Iₙ)`. -/
def unitJacobianEstimatorSet {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  { g | ∃ Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
      IsWeaklyDiffWithMoments μ σ g Dg ∧
        ∫ y, frobeniusSq (Dg y) ∂(multivariateGaussian μ (σ ^ 2 • 1)) = 1 }

/-- Unfolding lemma for `unitJacobianEstimatorSet`. -/
theorem unitJacobianEstimatorSet_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    unitJacobianEstimatorSet μ σ =
      { g | ∃ Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
          IsWeaklyDiffWithMoments μ σ g Dg ∧
            ∫ y, frobeniusSq (Dg y) ∂(multivariateGaussian μ (σ ^ 2 • 1)) = 1 } := by rfl

/-- Membership characterization for `unitJacobianEstimatorSet`. -/
@[simp, grind =]
theorem mem_unitJacobianEstimatorSet_iff {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    g ∈ unitJacobianEstimatorSet μ σ ↔
      ∃ Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        IsWeaklyDiffWithMoments μ σ g Dg ∧
          ∫ y, frobeniusSq (Dg y) ∂(multivariateGaussian μ (σ ^ 2 • 1)) = 1 := by rfl

private lemma measurable_frobeniusSq_comp {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {A : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable fun x ↦ frobeniusSq (A x) := by
  simp_rw [frobeniusSq_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA))).pow_const 2

/-- Change-of-variables identity equating `𝔼[frobeniusSq (Dg (Y ·))]` under `P` with the Gaussian
expectation under `multivariateGaussian μ (σ ^ 2 • 1)` whenever `Y` has that law. -/
theorem integral_frobeniusSq_comp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) (hDg : Measurable Dg) :
    ∫ x, frobeniusSq (Dg (Y x)) ∂P =
      ∫ y, frobeniusSq (Dg y) ∂(multivariateGaussian μ (σ ^ 2 • 1)) := by
  rw [← hY.map_eq,
    integral_map hY.aemeasurable (measurable_frobeniusSq_comp hDg).aestronglyMeasurable]

/-- Equivalence of membership in `unitJacobianEstimatorSet μ σ` with
`∫ x, frobeniusSq (Dg (Y x)) ∂P = 1` for any `Y` distributed as
`multivariateGaussian μ (σ ^ 2 • 1)` under `P`. -/
theorem mem_unitJacobianEstimatorSet_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    g ∈ unitJacobianEstimatorSet μ σ ↔
      ∃ Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        IsWeaklyDiffWithMoments μ σ g Dg ∧ ∫ x, frobeniusSq (Dg (Y x)) ∂P = 1 := by
  rw [mem_unitJacobianEstimatorSet_iff]
  exact exists_congr fun Dg ↦ and_congr_right fun hg ↦
    (integral_frobeniusSq_comp_eq hY hg.measurable_deriv).symm ▸ Iff.rfl

/-- Affine test estimator `g_⋆(y) = (√n)⁻¹ • y + b` used to establish the minimax lower bound. -/
def minimaxTestEstimator {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((√(n : ℝ))⁻¹) • y + b

/-- Unfolding lemma for `minimaxTestEstimator`. -/
theorem minimaxTestEstimator_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    minimaxTestEstimator b = fun y ↦ ((√(n : ℝ))⁻¹) • y + b := by rfl

/-- Pointwise evaluation of `minimaxTestEstimator`. -/
@[simp, grind =]
theorem minimaxTestEstimator_apply {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    minimaxTestEstimator b y = ((√(n : ℝ))⁻¹) • y + b := by rfl

/-- Measurability of `minimaxTestEstimator b`. -/
@[fun_prop]
theorem measurable_minimaxTestEstimator {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    Measurable (minimaxTestEstimator b) := by
  rw [minimaxTestEstimator_def]; fun_prop

private lemma frobeniusSq_smul_one {n : ℕ} (c : ℝ) :
    frobeniusSq (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * c ^ 2 := by
  rw [frobeniusSq_def]
  have hrow (i : Fin n) :
      ∑ j : Fin n, ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 = c ^ 2 := by
    have hpt (j : Fin n) :
        ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 = if i = j then c ^ 2 else 0 := by
      by_cases hij : i = j <;> simp [hij]
    simp_rw [hpt]
    simp [Finset.sum_ite_eq]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma frobeniusSq_inv_sqrt_smul_one {n : ℕ} (hn : 0 < n) :
    frobeniusSq (((√(n : ℝ))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [frobeniusSq_smul_one, inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']

/-- `minimaxTestEstimator b` satisfies `IsWeaklyDiffWithMoments` with constant Jacobian
`(√n)⁻¹ • 1`. -/
theorem isWeaklyDiffWithMoments_minimaxTestEstimator {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyDiffWithMoments μ σ (minimaxTestEstimator b)
      (fun _ ↦ ((√(n : ℝ))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let c : ℝ := (√(n : ℝ))⁻¹
  refine
    { measurable_val := measurable_minimaxTestEstimator b
      measurable_deriv := measurable_const
      line_integral_ae := Filter.Eventually.of_forall fun p i ↦ ?_
      exists_inflated_moments := ⟨1, one_pos, ?_, integrable_const _⟩ }
  · have hsum : (fun _ : ℝ ↦
        ∑ j : Fin n, p.2 j * ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)) =
          fun _ ↦ c * p.2 i := by
      ext _t
      have hterm (j : Fin n) :
          p.2 j * ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) =
            if i = j then c * p.2 i else 0 := by
        by_cases hij : i = j
        · subst hij; simp [mul_comm]
        · simp [hij, Matrix.one_apply_ne hij]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq]
    rw [hsum]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    simp only [minimaxTestEstimator_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c]
    ring
  · let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      multivariateGaussian μ (((1 + (1 : ℝ)) * σ ^ 2) • 1)
    have hlp : MemLp (minimaxTestEstimator b) 4 ν := by
      rw [minimaxTestEstimator_def]
      exact ((IsGaussian.memLp_id ν 4 (by simp)).const_smul c).add (memLp_const b)
    exact hlp.integrable_norm_pow (by norm_num)

/-- For `0 < n`, `minimaxTestEstimator b` belongs to `unitJacobianEstimatorSet μ σ`. -/
theorem minimaxTestEstimator_mem_unitJacobianEstimatorSet {n : ℕ} (hn : 0 < n)
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    minimaxTestEstimator b ∈ unitJacobianEstimatorSet μ σ := by
  rw [mem_unitJacobianEstimatorSet_iff]
  refine ⟨fun _ ↦ ((√(n : ℝ))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ),
    isWeaklyDiffWithMoments_minimaxTestEstimator μ σ b, ?_⟩
  simp_rw [frobeniusSq_inv_sqrt_smul_one hn]
  rw [integral_const, probReal_univ, one_smul]

/-- Nondegeneracy of `minimaxTestEstimator b`: for `0 < n`, `0 < σ`, `Y ~ N(μ, σ² Iₙ)`, and any
nonzero shift `b ≠ 0`, `0 < ∫ x, ‖minimaxTestEstimator b (Y x) - Y x‖ ^ 2 ∂P`. -/
theorem minimaxTestEstimator_nondegen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    0 < ∫ x, ‖minimaxTestEstimator b (Y x) - Y x‖ ^ 2 ∂P := by
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian μ (σ ^ 2 • 1)
  let c : ℝ := (√(n : ℝ))⁻¹ - 1
  let v : EuclideanSpace ℝ (Fin n) := c • μ + b
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmap : ∫ x, ‖minimaxTestEstimator b (Y x) - Y x‖ ^ 2 ∂P =
      ∫ y, ‖c • (y - μ) + v‖ ^ 2 ∂γ := by
    have hfun : (fun x ↦ ‖minimaxTestEstimator b (Y x) - Y x‖ ^ 2) =
        fun x ↦ ‖c • (Y x - μ) + v‖ ^ 2 := by
      ext x; congr 2; ext i
      simp only [minimaxTestEstimator_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, c, v]; ring
    have hmeas_norm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖c • (y - μ) + v‖ ^ 2) :=
      (((measurable_id.sub_const μ).const_smul c).add_const v).norm.pow_const 2
    rw [hfun]
    change (∫ x, ‖c • (Y x - μ) + v‖ ^ 2 ∂P) =
      ∫ y, ‖c • (y - μ) + v‖ ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • 1))
    rw [← hY.map_eq, integral_map hY.aemeasurable hmeas_norm.aestronglyMeasurable]
  have hid_lp : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 γ :=
    IsGaussian.memLp_two_id
  have hsub_lp : MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ y - μ) 2 γ :=
    hid_lp.sub (memLp_const μ)
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - μ‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).1 hsub_lp
  have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y - μ) γ :=
    hsub_lp.integrable one_le_two
  have hcross_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * c * ⟪y - μ, v⟫_ℝ) γ :=
    (((innerSL ℝ v).integrable_comp hsub_int).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [real_inner_comm])).const_mul (2 * c)
  have hcross_zero : ∫ y, 2 * c * ⟪y - μ, v⟫_ℝ ∂γ = 0 := by
    have hmean_sub : ∫ y, (y - μ) ∂γ = 0 := by
      rw [integral_sub (f := fun y : EuclideanSpace ℝ (Fin n) ↦ y) (g := fun _ ↦ μ)
          (hid_lp.integrable one_le_two) (integrable_const μ),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
    have heq : (fun y ↦ ⟪y - μ, v⟫_ℝ) = fun y ↦ (innerSL ℝ v) (y - μ) := by
      ext y; simp [real_inner_comm]
    rw [integral_const_mul, heq, (innerSL ℝ v).integral_comp_comm hsub_int, hmean_sub, map_zero,
      mul_zero]
  have hvar : ∫ y, ‖y - μ‖ ^ 2 ∂γ = (n : ℝ) * σ ^ 2 := by
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hid_lp μ,
      integral_id_multivariateGaussian, sub_self, norm_zero, sq, mul_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian μ hS]
    simp [Matrix.trace, Matrix.diag_apply]
  have hexp : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖c • (y - μ) + v‖ ^ 2) =
      fun y ↦ (c ^ 2 * ‖y - μ‖ ^ 2 + 2 * c * ⟪y - μ, v⟫_ℝ) + ‖v‖ ^ 2 := by
    ext y; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left]
    simp only [conj_trivial]; ring
  rw [hmap, hexp,
    integral_add (f := fun y ↦ c ^ 2 * ‖y - μ‖ ^ 2 + 2 * c * ⟪y - μ, v⟫_ℝ)
      (g := fun _ ↦ ‖v‖ ^ 2) ((hsq_int.const_mul (c ^ 2)).add hcross_int) (integrable_const _),
    integral_add (f := fun y ↦ c ^ 2 * ‖y - μ‖ ^ 2) (g := fun y ↦ 2 * c * ⟪y - μ, v⟫_ℝ)
      (hsq_int.const_mul (c ^ 2)) hcross_int,
    integral_const_mul, hvar, hcross_zero, add_zero, integral_const, probReal_univ, one_smul]
  by_cases hn1 : n = 1
  · have hc0 : c = 0 := by subst hn1; simp [c]
    have hv : v = b := by simp [v, hc0]
    rw [hc0, hv]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hb)]
  · have hsqrt_gt : 1 < √(n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hsqrt_gt).ne
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero hc_ne) (mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hσ)))
      (sq_nonneg _)

/-- Concrete nondegenerate witness in `unitJacobianEstimatorSet μ σ` for every `0 < n` and
`0 < σ`, given by `b = EuclideanSpace.single ⟨0, hn⟩ 1`. -/
theorem exists_minimaxTestEstimator_nondegen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    ∃ b : EuclideanSpace ℝ (Fin n), b ≠ 0 ∧
      minimaxTestEstimator b ∈ unitJacobianEstimatorSet μ σ ∧
      0 < ∫ x, ‖minimaxTestEstimator b (Y x) - Y x‖ ^ 2 ∂P := by
  let b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hb : b ≠ 0 := fun h0 ↦ by
    have hnorm : ‖b‖ = 0 := by rw [h0, norm_zero]
    simp [b] at hnorm
  exact ⟨b, hb, minimaxTestEstimator_mem_unitJacobianEstimatorSet hn μ σ b,
    minimaxTestEstimator_nondegen hn hσ hY hb⟩

/-- Exact small-noise reducible variance of `minimaxTestEstimator b` under any
`IsMatrixAntitheticScheme`. -/
theorem reducibleVarianceLimit_minimaxTestEstimator {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) (b : EuclideanSpace ℝ (Fin n)) :
    reducibleVarianceLimit P Y (antitheticOmega M Z) (minimaxTestEstimator b) =
      8 * σ ^ 4 / ((K : ℝ) - 1) +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / ((K : ℝ) * (n : ℝ))) *
          ∫ x, frobeniusSq (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
            ⟨1, hM.two_le_folds⟩ x) ∂P := by
  have := hY.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsymm (y : EuclideanSpace ℝ (Fin n)) :
      symmJacobian (fun _ ↦ ((√(n : ℝ))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
        ((√(n : ℝ))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [symmJacobian_apply, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [reducibleVarianceLimit_matrixAntithetic hM hY_meas hY
    (isWeaklyDiffWithMoments_minimaxTestEstimator μ σ b)]
  simp_rw [hsymm, frobeniusSq_inv_sqrt_smul_one hn, trace_smul_one_mul_mul_transpose]
  rw [integral_const, probReal_univ, one_smul, mul_one, integral_const_mul, inv_pow,
    Real.sq_sqrt hn_pos.le]; ring

end EstimatorClassAndTestFunction

/-! ### 2. Worst-Case Reducible Variance and Completeness Guards -/

section WorstCaseRisk

/-- Worst-case small-noise reducible variance `sup_{g ∈ 𝒢} lim_{α → 0⁺} 𝔼[Var[CV_α | Y]]`
over `unitJacobianEstimatorSet μ σ`. -/
def worstCaseReducibleVariance {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (reducibleVarianceLimit P Y ω '' unitJacobianEstimatorSet μ σ)

/-- Unfolding lemma for `worstCaseReducibleVariance`. -/
theorem worstCaseReducibleVariance_def {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) :
    worstCaseReducibleVariance P μ σ Y =
      fun ω : Fin K → Ω → EuclideanSpace ℝ (Fin n) ↦
        sSup (reducibleVarianceLimit P Y ω '' unitJacobianEstimatorSet μ σ) := by rfl

/-- Pointwise evaluation of `worstCaseReducibleVariance`. -/
@[simp, grind =]
theorem worstCaseReducibleVariance_apply {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) :
    worstCaseReducibleVariance P μ σ Y ω =
      sSup (reducibleVarianceLimit P Y ω '' unitJacobianEstimatorSet μ σ) := by rfl

/-- `unitJacobianEstimatorSet μ σ` is nonempty whenever `0 < n`. -/
theorem nonempty_unitJacobianEstimatorSet {n : ℕ} (hn : 0 < n)
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    (unitJacobianEstimatorSet μ σ).Nonempty :=
  ⟨minimaxTestEstimator 0, minimaxTestEstimator_mem_unitJacobianEstimatorSet hn μ σ 0⟩

/-- The image of `unitJacobianEstimatorSet μ σ` under `reducibleVarianceLimit` is nonempty
whenever `0 < n`. -/
theorem nonempty_reducibleVarianceLimit_image {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (hn : 0 < n) (P : Measure Ω) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) :
    (reducibleVarianceLimit P Y ω '' unitJacobianEstimatorSet μ σ).Nonempty :=
  (nonempty_unitJacobianEstimatorSet hn μ σ).image _

private lemma frobeniusSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq Aᵀ = frobeniusSq A := by
  rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm]; rfl

private lemma frobeniusSq_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq (A * B) ≤ frobeniusSq A * frobeniusSq B := by
  rw [frobeniusSq_def]
  have hle :
      ∑ i : Fin l, ∑ j : Fin n, ((A * B) i j) ^ 2 ≤
        ∑ i : Fin l, ∑ j : Fin n, (∑ r : Fin m, A i r ^ 2) * (∑ r : Fin m, B r j ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ A i r) (fun r ↦ B r j)
  refine hle.trans_eq ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm (f := fun j (r : Fin m) ↦ B r j ^ 2)]

private lemma sq_trace_mul_transpose_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ((A * Bᵀ).trace) ^ 2 ≤ frobeniusSq A * frobeniusSq B := by
  have htr : (A * Bᵀ).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hA : frobeniusSq A = ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 := by
    rw [frobeniusSq_def, Fintype.sum_prod_type]
  have hB : frobeniusSq B = ∑ p : Fin n × Fin n, B p.1 p.2 ^ 2 := by
    rw [frobeniusSq_def, Fintype.sum_prod_type]
  rw [htr, hA, hB]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n ↦ A p.1 p.2) (fun p : Fin n × Fin n ↦ B p.1 p.2)

private lemma abs_trace_mul_mul_transpose_le {n : ℕ} (H D : Matrix (Fin n) (Fin n) ℝ) :
    |(H * D * H * Dᵀ).trace| ≤ frobeniusSq H * frobeniusSq D := by
  have hassoc : H * D * H * Dᵀ = (H * D) * (D * Hᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsq : ((H * D * H * Dᵀ).trace) ^ 2 ≤ (frobeniusSq H * frobeniusSq D) ^ 2 := by
    calc ((H * D * H * Dᵀ).trace) ^ 2
        = (((H * D) * (D * Hᵀ)ᵀ).trace) ^ 2 := by rw [hassoc]
      _ ≤ frobeniusSq (H * D) * frobeniusSq (D * Hᵀ) :=
          sq_trace_mul_transpose_le (H * D) (D * Hᵀ)
      _ ≤ (frobeniusSq H * frobeniusSq D) * (frobeniusSq D * frobeniusSq Hᵀ) :=
          mul_le_mul (frobeniusSq_mul_le H D) (frobeniusSq_mul_le D Hᵀ)
            (frobeniusSq_nonneg _) (mul_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _))
      _ = (frobeniusSq H * frobeniusSq D) ^ 2 := by rw [frobeniusSq_transpose]; ring
  have hnn : 0 ≤ frobeniusSq H * frobeniusSq D :=
    mul_nonneg (frobeniusSq_nonneg H) (frobeniusSq_nonneg D)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hnn)

private lemma frobeniusSq_antitheticCrossDev_le {Ω : Type*} {n d K : ℕ} (hK : 2 ≤ K)
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hco : ∀ k : Fin K, ∀ x : Ω, M k x * (M k x)ᵀ = 1) (j k : Fin K) (x : Ω) :
    frobeniusSq (antitheticCrossDev M j k x) ≤ 4 * (n : ℝ) ^ 2 := by
  have hK1 : 1 ≤ (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hinv_le : 1 / ((K : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hK1 (by linarith)
  have hinv_nn : 0 ≤ 1 / ((K : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hentry (i i' : Fin n) : (antitheticCrossDev M j k x i i') ^ 2 ≤ 4 := by
    have h1 : |(M j x * (M k x)ᵀ) i i'| ≤ 1 :=
      abs_mul_transpose_entry_le_one (hco j x) (hco k x) i i'
    have h2 : |((1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i'| ≤ 1 := by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hinv_nn]
      by_cases hii' : i = i'
      · subst hii'; simpa using hinv_le
      · simp [Matrix.one_apply_ne hii']
    have habs : |antitheticCrossDev M j k x i i'| ≤ 2 := by
      rw [antitheticCrossDev_apply, Matrix.add_apply]
      exact (abs_add_le _ _).trans (by linarith)
    calc (antitheticCrossDev M j k x i i') ^ 2
        = |antitheticCrossDev M j k x i i'| ^ 2 := (sq_abs _).symm
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 4 := by norm_num
  rw [frobeniusSq_def]
  calc ∑ i : Fin n, ∑ i' : Fin n, (antitheticCrossDev M j k x i i') ^ 2
      ≤ ∑ _i : Fin n, ∑ _i' : Fin n, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hentry i i'
    _ = 4 * (n : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma measurable_trace_mul_mul_transpose {α : Type*} [MeasurableSpace α] {n : ℕ}
    {H D : α → Matrix (Fin n) (Fin n) ℝ} (hH : Measurable H) (hD : Measurable D) :
    Measurable fun x ↦ (H x * D x * H x * (D x)ᵀ).trace := by
  have hentryH (i j : Fin n) : Measurable fun x ↦ H x i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)
  have hentryD (i j : Fin n) : Measurable fun x ↦ D x i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun a _ ↦
    Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  refine (Finset.measurable_sum Finset.univ fun c _ ↦ ?_).mul (hentryD a b)
  exact (Finset.measurable_sum Finset.univ fun r _ ↦ (hentryH a r).mul (hentryD r c)).mul
    (hentryH c b)

/-- For every `IsMatrixAntitheticScheme`, the image of `unitJacobianEstimatorSet μ σ` under
`reducibleVarianceLimit P Y (antitheticOmega M Z)` is bounded above. -/
theorem bddAbove_reducibleVarianceLimit_image {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    BddAbove
      (reducibleVarianceLimit P Y (antitheticOmega M Z) '' unitJacobianEstimatorSet μ σ) := by
  refine ⟨8 * σ ^ 4 / ((K : ℝ) - 1) +
    (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) * (4 * (n : ℝ) ^ 2), ?_⟩
  rintro _ ⟨g, hg_mem, rfl⟩
  rw [mem_unitJacobianEstimatorSet_iff_of_hasLaw hY] at hg_mem
  obtain ⟨Dg, hg, hnorm⟩ := hg_mem
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hc1_nn : 0 ≤ 8 * σ ^ 4 / ((K : ℝ) - 1) := div_nonneg (by positivity) hK1_pos.le
  have hc2_nn : 0 ≤ 8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK1_pos.le) (by positivity)) hK_pos.le
  have hH_int : Integrable (fun x ↦ frobeniusSq (symmJacobian Dg (Y x))) P :=
    integrable_frobeniusSq_symmJacobian_comp hM.sigma_pos hY hg
  have hDg_int : Integrable (fun x ↦ frobeniusSq (Dg (Y x))) P :=
    integrable_frobeniusSq_deriv_comp hM.sigma_pos hY hg
  have hH_le_one : ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P ≤ 1 :=
    (integral_mono hH_int hDg_int fun x ↦ frobeniusSq_symmJacobian_le Dg (Y x)).trans_eq hnorm
  let k0 : Fin K := ⟨0, by have := hM.two_le_folds; omega⟩
  let k1 : Fin K := ⟨1, hM.two_le_folds⟩
  let D : Ω → Matrix (Fin n) (Fin n) ℝ := antitheticCrossDev M k0 k1
  let trFun : Ω → ℝ := fun x ↦
    (symmJacobian Dg (Y x) * D x * symmJacobian Dg (Y x) * (D x)ᵀ).trace
  have htr_meas : Measurable trFun :=
    measurable_trace_mul_mul_transpose
      ((measurable_symmJacobian hg.measurable_deriv).comp hY_meas)
      (measurable_antitheticCrossDev (hM.measurable_M k0) (hM.measurable_M k1))
  have hpt_abs (x : Ω) :
      |trFun x| ≤ 4 * (n : ℝ) ^ 2 * frobeniusSq (symmJacobian Dg (Y x)) := by
    calc |trFun x|
        ≤ frobeniusSq (symmJacobian Dg (Y x)) * frobeniusSq (D x) :=
          abs_trace_mul_mul_transpose_le (symmJacobian Dg (Y x)) (D x)
      _ ≤ frobeniusSq (symmJacobian Dg (Y x)) * (4 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (frobeniusSq_antitheticCrossDev_le hM.two_le_folds hM.coisometry k0 k1 x)
            (frobeniusSq_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * frobeniusSq (symmJacobian Dg (Y x)) := by ring
  have htr_int : Integrable trFun P :=
    (hH_int.const_mul (4 * (n : ℝ) ^ 2)).mono' htr_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hpt_abs x))
  have htr_le : ∫ x, trFun x ∂P ≤ 4 * (n : ℝ) ^ 2 := by
    calc ∫ x, trFun x ∂P
        ≤ ∫ x, 4 * (n : ℝ) ^ 2 * frobeniusSq (symmJacobian Dg (Y x)) ∂P :=
          integral_mono htr_int (hH_int.const_mul _) fun x ↦ (le_abs_self _).trans (hpt_abs x)
      _ = 4 * (n : ℝ) ^ 2 * ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P := integral_const_mul _ _
      _ ≤ 4 * (n : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hH_le_one (by positivity)
      _ = 4 * (n : ℝ) ^ 2 := mul_one _
  rw [reducibleVarianceLimit_matrixAntithetic hM hY_meas hY hg]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hH_le_one hc1_nn).trans_eq (mul_one _))
    (mul_le_mul_of_nonneg_left htr_le hc2_nn)

end WorstCaseRisk

/-! ### 3. Minimax Lower Bound, Attainment, and Joint-Normality Characterization -/

section MinimaxCharacterization

/-- Quantitative lower bound on `worstCaseReducibleVariance` for any `IsMatrixAntitheticScheme`,
obtained by evaluating at `minimaxTestEstimator`. -/
theorem le_worstCaseReducibleVariance_matrixAntithetic
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    8 * σ ^ 4 / ((K : ℝ) - 1) +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / ((K : ℝ) * (n : ℝ))) *
          ∫ x, frobeniusSq (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
            ⟨1, hM.two_le_folds⟩ x) ∂P ≤
      worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) := by
  let b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  rw [worstCaseReducibleVariance_apply,
    ← reducibleVarianceLimit_minimaxTestEstimator hn hM hY_meas hY b]
  exact le_csSup (bddAbove_reducibleVarianceLimit_image hM hY_meas hY)
    ⟨minimaxTestEstimator b, minimaxTestEstimator_mem_unitJacobianEstimatorSet hn μ σ b, rfl⟩

/-- Universal minimax lower bound `8 σ⁴ / (K - 1) ≤ worstCaseReducibleVariance` for every
`IsMatrixAntitheticScheme` when `0 < n`. -/
theorem eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    8 * σ ^ 4 / ((K : ℝ) - 1) ≤
      worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) := by
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoef_nn : 0 ≤ 8 * ((K : ℝ) - 1) * σ ^ 4 / ((K : ℝ) * (n : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK1_pos.le) (by positivity))
      (mul_nonneg hK_pos.le hn_pos.le)
  have hint_nn : 0 ≤ ∫ x, frobeniusSq (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
      ⟨1, hM.two_le_folds⟩ x) ∂P :=
    integral_nonneg fun x ↦ frobeniusSq_nonneg _
  exact (le_add_of_nonneg_right (mul_nonneg hcoef_nn hint_nn)).trans
    (le_worstCaseReducibleVariance_matrixAntithetic hn hM hY_meas hY)

/-- Whenever `(ω¹,…,ωᴷ)` is jointly Gaussian under `P`, `worstCaseReducibleVariance` attains the
minimax value `8 σ⁴ / (K - 1)`. -/
theorem worstCaseReducibleVariance_eq_of_hasGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hG : HasGaussianLaw (fun x k ↦ antitheticOmega M Z k x) P) :
    worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) =
      8 * σ ^ 4 / ((K : ℝ) - 1) := by
  refine le_antisymm ?_
    (eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance hn hM hY_meas hY)
  let k0 : Fin K := ⟨0, by have := hM.two_le_folds; omega⟩
  let k1 : Fin K := ⟨1, hM.two_le_folds⟩
  have hoff := (hasGaussianLaw_antitheticOmega_iff_offDiag hM).mp hG k0 k1 (by simp [k0, k1])
  have hD0 : ∀ᵐ x ∂P, antitheticCrossDev M k0 k1 x = 0 := by
    filter_upwards [hoff] with x hx
    rw [antitheticCrossDev_apply, hx, neg_smul, neg_add_cancel]
  rw [worstCaseReducibleVariance_apply]
  refine csSup_le (nonempty_reducibleVarianceLimit_image hn P μ σ Y _) ?_
  rintro _ ⟨g, hg_mem, rfl⟩
  rw [mem_unitJacobianEstimatorSet_iff_of_hasLaw hY] at hg_mem
  obtain ⟨Dg, hg, hnorm⟩ := hg_mem
  exact reducibleVarianceLimit_le_of_antitheticCrossDev_ae_zero hM hY_meas hY hg hD0 hnorm.le

private lemma frobeniusSq_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    frobeniusSq A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [frobeniusSq_def] at h0
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)).mp h0
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg (A i j')).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobeniusSq_def]

/-- Characterization of minimax attainment: for `0 < n`, an admissible matrix antithetic scheme
attains `worstCaseReducibleVariance = 8 σ⁴ / (K - 1)` if and only if `(ω¹,…,ωᴷ)` is jointly
Gaussian under `P`. -/
theorem worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) = 8 * σ ^ 4 / ((K : ℝ) - 1) ↔
      HasGaussianLaw (fun x k ↦ antitheticOmega M Z k x) P := by
  refine ⟨fun heq ↦ ?_, worstCaseReducibleVariance_eq_of_hasGaussianLaw hn hM hY_meas hY⟩
  have := hY.isProbabilityMeasure
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k0 : Fin K := ⟨0, by have := hM.two_le_folds; omega⟩
  let k1 : Fin K := ⟨1, hM.two_le_folds⟩
  let D : Ω → Matrix (Fin n) (Fin n) ℝ := antitheticCrossDev M k0 k1
  have hcoef_pos : 0 < 8 * ((K : ℝ) - 1) * σ ^ 4 / ((K : ℝ) * (n : ℝ)) :=
    div_pos (mul_pos (mul_pos (by norm_num) hK1_pos) (pow_pos hM.sigma_pos 4))
      (mul_pos hK_pos hn_pos)
  have hle := (le_worstCaseReducibleVariance_matrixAntithetic hn hM hY_meas hY).trans_eq heq
  have hint_nn : 0 ≤ ∫ x, frobeniusSq (D x) ∂P := integral_nonneg fun _ ↦ frobeniusSq_nonneg _
  have hint_zero : ∫ x, frobeniusSq (D x) ∂P = 0 := by
    let coef : ℝ := 8 * ((K : ℝ) - 1) * σ ^ 4 / ((K : ℝ) * (n : ℝ))
    have hmul_eq : coef * ∫ x, frobeniusSq (D x) ∂P = 0 :=
      le_antisymm (by dsimp only [coef]; linarith) (mul_nonneg hcoef_pos.le hint_nn)
    exact (mul_eq_zero.mp hmul_eq).resolve_left hcoef_pos.ne'
  have hD_meas : Measurable D :=
    measurable_antitheticCrossDev (hM.measurable_M k0) (hM.measurable_M k1)
  have hD_int : Integrable (fun x ↦ frobeniusSq (D x)) P :=
    Integrable.of_bound (measurable_frobeniusSq_comp hD_meas).aestronglyMeasurable
      (4 * (n : ℝ) ^ 2) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (frobeniusSq_nonneg _)]
        exact frobeniusSq_antitheticCrossDev_le hM.two_le_folds hM.coisometry k0 k1 x)
  have hfrob_ae0 : ∀ᵐ x ∂P, frobeniusSq (D x) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ frobeniusSq_nonneg _) hD_int).mp hint_zero
  rw [hasGaussianLaw_antitheticOmega_iff_offDiag hM]
  intro j k hjk
  let idx₀ : Fin 2 → Fin K := fun t ↦ if t = 0 then k0 else k1
  let idx : Fin 2 → Fin K := fun t ↦ if t = 0 then j else k
  have hinj₀ : Function.Injective idx₀ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [idx₀, k0, k1]
  have hinj : Function.Injective idx := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [idx]
  have hlaw := hM.exchangeable_M.blockLaw_eq idx₀ idx hinj₀ hinj
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def] at hlaw
  let φ : (Fin 2 → Matrix (Fin n) (Fin d) ℝ) → ℝ :=
    fun p ↦ frobeniusSq (p 0 * (p 1)ᵀ + (1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hφ_meas : Measurable φ := by
    have hp0 : Measurable (fun p : Fin 2 → Matrix (Fin n) (Fin d) ℝ ↦ p 0) :=
      measurable_pi_apply (0 : Fin 2)
    have hp1 : Measurable (fun p : Fin 2 → Matrix (Fin n) (Fin d) ℝ ↦ p 1) :=
      measurable_pi_apply (1 : Fin 2)
    refine measurable_frobeniusSq_comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun i' ↦ ?_)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (Finset.measurable_sum Finset.univ fun r _ ↦ ?_).add_const _
    exact (((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hp0))).mul
      (((measurable_pi_apply r).comp ((measurable_pi_apply i').comp hp1)))
  have hm₀ : Measurable (fun x (t : Fin 2) ↦ M (idx₀ t) x) :=
    Measurable.of_eval fun t ↦ hM.measurable_M (idx₀ t)
  have hm : Measurable (fun x (t : Fin 2) ↦ M (idx t) x) :=
    Measurable.of_eval fun t ↦ hM.measurable_M (idx t)
  have hφ_eq (x : Ω) : φ (fun t ↦ M (idx₀ t) x) = frobeniusSq (D x) := by
    dsimp only [φ, idx₀, D]; simp [antitheticCrossDev_apply]
  have hnull₀ : P { x | φ (fun t ↦ M (idx₀ t) x) ≠ 0 } = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [hfrob_ae0] with x hx using by rw [hφ_eq x, hx]
  have hnull : P { x | φ (fun t ↦ M (idx t) x) ≠ 0 } = 0 := by
    have hs : MeasurableSet (φ ⁻¹' ({0}ᶜ : Set ℝ)) :=
      hφ_meas (isClosed_singleton.isOpen_compl.measurableSet)
    have hm_eq := congrArg (fun ν ↦ ν (φ ⁻¹' ({0}ᶜ : Set ℝ))) hlaw
    rw [Measure.map_apply hm₀ hs, Measure.map_apply hm hs] at hm_eq
    exact hm_eq.symm.trans hnull₀
  filter_upwards [ae_iff.mpr hnull] with x hx
  simpa [idx, neg_smul] using eq_neg_of_add_eq_zero_left (frobeniusSq_eq_zero_iff.mp hx)

/-- Stacked-vector version of `worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw`:
for `0 < n`, `worstCaseReducibleVariance = 8 σ⁴ / (K - 1)` if and only if
`stackedAntitheticOmega M Z` has a Gaussian law under `P`. -/
theorem worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw_stacked
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (hn : 0 < n) {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) = 8 * σ ^ 4 / ((K : ℝ) - 1) ↔
      HasGaussianLaw (stackedAntitheticOmega M Z) P :=
  (worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw hn hM hY_meas hY).trans
    hasGaussianLaw_antitheticOmega_iff_stacked

end MinimaxCharacterization

/-! ### 4. Scheme-Class Infimum, Shifted Jointly Normal Attainment, and Rademacher Comparison -/

section MinimaxInfimumAndRademacher

/-- Shifted data observation `Y(y, z, π) = y + μ` on `JointNormalSpace n K`, realizing
`N(μ, σ² Iₙ)` for arbitrary mean `μ`. -/
def jointNormalShiftedY (n K : ℕ) (μ : EuclideanSpace ℝ (Fin n))
    (x : JointNormalSpace n K) : EuclideanSpace ℝ (Fin n) :=
  jointNormalY n K x + μ

/-- Unfolding lemma for `jointNormalShiftedY`. -/
theorem jointNormalShiftedY_def (n K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) :
    jointNormalShiftedY n K μ = fun x : JointNormalSpace n K ↦ jointNormalY n K x + μ := by rfl

/-- Pointwise evaluation of `jointNormalShiftedY`. -/
@[simp, grind =]
theorem jointNormalShiftedY_apply (n K : ℕ) (μ : EuclideanSpace ℝ (Fin n))
    (x : JointNormalSpace n K) :
    jointNormalShiftedY n K μ x = jointNormalY n K x + μ := by rfl

/-- Measurability of `jointNormalShiftedY n K μ`. -/
@[fun_prop]
theorem measurable_jointNormalShiftedY (n K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) :
    Measurable (jointNormalShiftedY n K μ) := by
  rw [jointNormalShiftedY_def]
  exact (measurable_jointNormalY n K).add_const μ

/-- Under `jointNormalMeasure n K σ`, `jointNormalShiftedY n K μ` has law `N(μ, σ² Iₙ)`. -/
theorem hasLaw_jointNormalShiftedY (n K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    HasLaw (jointNormalShiftedY n K μ) (multivariateGaussian μ (σ ^ 2 • 1))
      (jointNormalMeasure n K σ) := by
  have : IsProbabilityMeasure (uniformPermMeasure K) := isProbabilityMeasure_uniformPermMeasure K
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  refine ⟨(measurable_jointNormalShiftedY n K μ).aemeasurable, ?_⟩
  have hcomp : jointNormalShiftedY n K μ = (fun y ↦ μ + (1 : ℝ) • y) ∘ Prod.fst := by
    ext x i; simp [jointNormalShiftedY_apply, jointNormalY_apply, add_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, jointNormalMeasure_def,
    measurePreserving_fst.map_eq,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS μ 1]
  simp

/-- The shifted jointly normal centering construction satisfies `IsMatrixAntitheticScheme` for
every `2 ≤ K`, `0 < σ`, and `μ`. -/
theorem isMatrixAntitheticScheme_jointNormalShifted {n K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    IsMatrixAntitheticScheme (jointNormalMeasure n K σ) (jointNormalShiftedY n K μ)
      (jointNormalZ n K) (jointNormalM n K) σ := by
  have hbase := isMatrixAntitheticScheme_jointNormal (n := n) hK hσ
  have hind : IndepFun (fun x ↦ (jointNormalZ n K x, fun k ↦ jointNormalM n K k x))
      (jointNormalShiftedY n K μ) (jointNormalMeasure n K σ) := by
    rw [jointNormalShiftedY_def]
    exact hbase.indep_data.comp measurable_id (measurable_id.add_const μ)
  exact ⟨hbase.two_le_folds, hbase.dim_le, hbase.sigma_pos, hind, hbase.indep_matrices_Z,
    hbase.law_Z, hbase.measurable_M, hbase.exchangeable_M, hbase.coisometry, hbase.sum_zero⟩

/-- For every `0 < n`, `2 ≤ K`, `0 < σ`, and `μ`, the shifted jointly normal scheme attains the
minimax worst-case reducible variance `8 σ⁴ / (K - 1)`. -/
theorem worstCaseReducibleVariance_jointNormalShifted
    {n K : ℕ} (hn : 0 < n) (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    worstCaseReducibleVariance (jointNormalMeasure n K σ) μ σ (jointNormalShiftedY n K μ)
      (antitheticOmega (jointNormalM n K) (jointNormalZ n K)) =
        8 * σ ^ 4 / ((K : ℝ) - 1) :=
  worstCaseReducibleVariance_eq_of_hasGaussianLaw hn
    (isMatrixAntitheticScheme_jointNormalShifted hK hσ μ)
    (measurable_jointNormalShiftedY n K μ)
    (hasLaw_jointNormalShiftedY n K μ σ)
    (hasGaussianLaw_jointNormalOmega n K σ)

/-- Set of worst-case small-noise reducible variances achievable by `K`-fold matrix antithetic
randomization schemes (`IsMatrixAntitheticScheme`) for `Y ~ N(μ, σ² Iₙ)`. -/
def achievableAntitheticRisks {n : ℕ} (K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Set ℝ :=
  { r : ℝ | ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y : Ω → EuclideanSpace ℝ (Fin n)) (Z : Ω → EuclideanSpace ℝ (Fin d))
      (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ),
      Measurable Y ∧ HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P ∧
        IsMatrixAntitheticScheme P Y Z M σ ∧
        r = worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) }

/-- Unfolding lemma for `achievableAntitheticRisks`. -/
theorem achievableAntitheticRisks_def {n : ℕ} (K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    achievableAntitheticRisks K μ σ =
      { r : ℝ | ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (Y : Ω → EuclideanSpace ℝ (Fin n)) (Z : Ω → EuclideanSpace ℝ (Fin d))
          (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ),
          Measurable Y ∧ HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P ∧
            IsMatrixAntitheticScheme P Y Z M σ ∧
            r = worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) } := by rfl

/-- Membership characterization for `achievableAntitheticRisks`. -/
@[simp, grind =]
theorem mem_achievableAntitheticRisks_iff {n : ℕ} {K : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {σ r : ℝ} :
    r ∈ achievableAntitheticRisks K μ σ ↔
      ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Y : Ω → EuclideanSpace ℝ (Fin n)) (Z : Ω → EuclideanSpace ℝ (Fin d))
        (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ),
        Measurable Y ∧ HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P ∧
          IsMatrixAntitheticScheme P Y Z M σ ∧
          r = worstCaseReducibleVariance P μ σ Y (antitheticOmega M Z) := by rfl

private lemma eight_mul_sigma_pow_four_div_mem_achievableAntitheticRisks
    {n K : ℕ} (hn : 0 < n) (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    8 * σ ^ 4 / ((K : ℝ) - 1) ∈ achievableAntitheticRisks K μ σ :=
  ⟨K * n, JointNormalSpace n K, inferInstance, jointNormalMeasure n K σ,
    jointNormalShiftedY n K μ, jointNormalZ n K, jointNormalM n K,
    measurable_jointNormalShiftedY n K μ, hasLaw_jointNormalShiftedY n K μ σ,
    isMatrixAntitheticScheme_jointNormalShifted hK hσ μ,
    (worstCaseReducibleVariance_jointNormalShifted hn hK hσ μ).symm⟩

/-- `achievableAntitheticRisks K μ σ` is nonempty whenever `0 < n`, `2 ≤ K`, and `0 < σ`. -/
theorem nonempty_achievableAntitheticRisks
    {n K : ℕ} (hn : 0 < n) (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    (achievableAntitheticRisks K μ σ).Nonempty :=
  ⟨8 * σ ^ 4 / ((K : ℝ) - 1),
    eight_mul_sigma_pow_four_div_mem_achievableAntitheticRisks hn hK hσ μ⟩

/-- `achievableAntitheticRisks K μ σ` is bounded below by `8 σ⁴ / (K - 1)` whenever `0 < n`. -/
theorem bddBelow_achievableAntitheticRisks
    {n : ℕ} (hn : 0 < n) (K : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    BddBelow (achievableAntitheticRisks K μ σ) := by
  refine ⟨8 * σ ^ 4 / ((K : ℝ) - 1), ?_⟩
  rintro r ⟨d, Ω, _, P, Y, Z, M, hY_meas, hY, hM, rfl⟩
  exact eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance hn hM hY_meas hY

/-- Minimax theorem over all `K`-fold matrix antithetic schemes: for `0 < n`, `2 ≤ K`, `0 < σ`,
and any `μ`, `inf_{M ∈ ℳ} sup_{g ∈ 𝒢} lim_{α → 0⁺} 𝔼[Var[CV_α | Y]] = 8 σ⁴ / (K - 1)`. -/
theorem sInf_achievableAntitheticRisks_eq
    {n K : ℕ} (hn : 0 < n) (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    sInf (achievableAntitheticRisks K μ σ) = 8 * σ ^ 4 / ((K : ℝ) - 1) := by
  refine le_antisymm
    (csInf_le (bddBelow_achievableAntitheticRisks hn K μ σ)
      (eight_mul_sigma_pow_four_div_mem_achievableAntitheticRisks hn hK hσ μ))
    (le_csInf (nonempty_achievableAntitheticRisks hn hK hσ μ) ?_)
  rintro r ⟨d, Ω, _, P, Y, Z, M, hY_meas, hY, hM, rfl⟩
  exact eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance hn hM hY_meas hY

private lemma hasLaw_rademacherY (n : ℕ) {K : ℕ} (hKeven : Even K) (σ : ℝ) :
    HasLaw (rademacherY n K) (multivariateGaussian 0 (σ ^ 2 • 1)) (rademacherMeasure n K σ) := by
  have : Nonempty (BalancedRademacher K) := nonempty_balancedRademacher_of_even hKeven
  have : IsProbabilityMeasure (uniformBalancedRademacherMeasure K) := by
    rw [uniformBalancedRademacherMeasure_def]
    exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  refine ⟨(measurable_rademacherY n K).aemeasurable, ?_⟩
  rw [rademacherMeasure_def, rademacherY_def]
  exact measurePreserving_fst.map_eq

/-- Strict suboptimality of the balanced Rademacher scheme for even `K ≥ 4`, `0 < n`, and `0 < σ`:
its worst-case small-noise reducible variance strictly exceeds the minimax optimum
`8 σ⁴ / (K - 1)`. -/
theorem worstCaseReducibleVariance_rademacher_gt
    {n K : ℕ} (hn : 0 < n) (hK4 : 4 ≤ K) (hKeven : Even K) {σ : ℝ} (hσ : 0 < σ) :
    8 * σ ^ 4 / ((K : ℝ) - 1) <
      worstCaseReducibleVariance (rademacherMeasure n K σ) 0 σ (rademacherY n K)
        (antitheticOmega (rademacherM n K) (rademacherZ n K)) := by
  have hM := isMatrixAntitheticScheme_rademacher (n := n) (by omega : 2 ≤ K) hKeven hσ
  have hY_meas := measurable_rademacherY n K
  have hY_law := hasLaw_rademacherY n hKeven σ
  refine lt_of_le_of_ne
    (eight_mul_sigma_pow_four_div_le_worstCaseReducibleVariance hn hM hY_meas hY_law)
    fun heq ↦ not_hasGaussianLaw_rademacherOmega hn hK4 hKeven hσ ?_
  exact (worstCaseReducibleVariance_eq_minimax_iff_hasGaussianLaw hn hM hY_meas hY_law).mp
    heq.symm

/-- Sharpness of `4 ≤ K` in `worstCaseReducibleVariance_rademacher_gt`: at `K = 2`, the balanced
Rademacher scheme is jointly Gaussian and attains the minimax optimum `8 σ⁴`. -/
theorem worstCaseReducibleVariance_rademacher_two
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    worstCaseReducibleVariance (rademacherMeasure n 2 σ) 0 σ (rademacherY n 2)
      (antitheticOmega (rademacherM n 2) (rademacherZ n 2)) = 8 * σ ^ 4 := by
  have hKeven : Even 2 := by decide
  have hM := isMatrixAntitheticScheme_rademacher (n := n) le_rfl hKeven hσ
  rw [worstCaseReducibleVariance_eq_of_hasGaussianLaw hn hM (measurable_rademacherY n 2)
    (hasLaw_rademacherY n hKeven σ) (hasGaussianLaw_rademacherOmega_two hσ)]
  norm_num

end MinimaxInfimumAndRademacher

end Papers.arxiv_2608_08089
