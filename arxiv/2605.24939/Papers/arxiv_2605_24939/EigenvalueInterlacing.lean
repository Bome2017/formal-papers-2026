module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_24939.KLLogit

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Variance Concavity, Spectral Lower Bounds, and Rank-One Eigenvalue Interlacing

Concavity of variance under convex mixtures of probability measures, measurability and
integrability of minimum eigenvalues of statewise Fisher information and uncentered feature
second-moment matrices, density-ratio spectral lower bounds on bounded log-density balls,
singularity of `fimAt` along `onesVec` for simplex features, rank-one symmetric eigenvalue
interlacing, and affine/simplex coercivity of `fimAt` and `fimRho` in `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.variance_convexCombination_eq`,
  `Papers.arxiv_2605_24939.variance_convexCombination_ge`,
  `Papers.arxiv_2605_24939.fimAt_quadratic_eq_variance`: mixture variance identity, concavity
  of variance (`lem:app:concavity_of_var`), and variance representation of `fimAt`.
- `Papers.arxiv_2605_24939.measurable_minEigenvalue_fimAt`,
  `Papers.arxiv_2605_24939.measurable_minEigenvalue_featureCovAt`,
  `Papers.arxiv_2605_24939.integrable_minEigenvalue_fimAt`,
  `Papers.arxiv_2605_24939.integrable_minEigenvalue_featureCovAt`: measurability, `[0, 1]`
  bounds, and finite-measure integrability of minimum eigenvalues.
- `Papers.arxiv_2605_24939.integral_minEigenvalue_fimAt_ge`,
  `Papers.arxiv_2605_24939.integral_minEigenvalue_fimAt_piTheta_ge`,
  `Papers.arxiv_2605_24939.integral_minEigenvalue_featureCovAt_ge`,
  `Papers.arxiv_2605_24939.integral_minEigenvalue_featureCovAt_piTheta_ge`: density-ratio
  spectral lower bounds (`lemapp:mdp:lower_bound_log_density`,
  `lem:app:mdp:lower_bound_log_density_simplex`).
- `Papers.arxiv_2605_24939.fimAt_mulVec_onesVec_eq_zero`,
  `Papers.arxiv_2605_24939.minEigenvalue_fimAt_eq_zero_of_simplex`: singularity of `fimAt`
  under simplex sum-to-one features (`prp:app:mdp:singularity_of_fim_mdp_simplex`).
- `Papers.arxiv_2605_24939.eigenvalues₀_interlaces_add_vecMulVec`,
  `Papers.arxiv_2605_24939.eigenvaluesInc_interlaces_add_vecMulVec`: rank-one symmetric
  eigenvalue interlacing (`thm:app:bandit:Eigenvalue_Interlacing`).
- `Papers.arxiv_2605_24939.fimAt_mulVec_eq_perpOnes`,
  `Papers.arxiv_2605_24939.minEigenvalue_featureCovAt_mul_norm_sq_perpOnes_le`,
  `Papers.arxiv_2605_24939.minEigenvalue_featureCovAt_mul_norm_perpOnes_le`,
  `Papers.arxiv_2605_24939.norm_fimRho_mulVec_ge_affine`,
  `Papers.arxiv_2605_24939.norm_fimRho_mulVec_ge_simplex`: pointwise and integrated `fimRho`
  coercivity (`cor:app:mdp:spectrum_of_fim`).

## Source correspondence & errata

Corresponds to `log_lin_conv_arxiv.tex` (`L2313–2520`,
`arXiv:2605.24939v1`). In `prp:app:mdp:singularity_of_fim_mdp_simplex` (`L2449`) and
`cor:app:mdp:spectrum_of_fim` (`L2473`), `\ref{asp:app:mdp:max_set_affine}` is cited by label typo
in place of the simplex sum-to-one condition `∑ i, g_i(s, a) = 1` (`L2453` uses `g(s, a)ᵀ 1 = 1`);
in `lemapp:mdp:lower_bound_log_density` (`L2407–2409`), `\int_A` is written for `\int_S`, and in
`cor:app:mdp:spectrum_of_fim` (`L2504`), `/K` is written for `/p`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Concavity of Variance under Convex Combinations of Probability Measures -/

section ConcavityOfVariance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProbabilityMeasure_convexCombination (P₁ P₂ : Measure Ω)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₂) where
  measure_univ := by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hq₀ (sub_nonneg.mpr hq₁), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_convexCombination (P₁ P₂ : Measure Ω) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {Y : Ω → ℝ} (hY₁ : Integrable Y P₁) (hY₂ : Integrable Y P₂) :
    ∫ ω, Y ω ∂(ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₂) =
      q * ∫ ω, Y ω ∂P₁ + (1 - q) * ∫ ω, Y ω ∂P₂ := by
  rw [integral_add_measure (hY₁.smul_measure ENNReal.ofReal_ne_top)
      (hY₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hq₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₁), smul_eq_mul, smul_eq_mul]

/-- Exact mixture variance identity for `P = q • P₁ + (1 - q) • P₂` (`L2339–2345`). -/
theorem variance_convexCombination_eq (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {X : Ω → ℝ}
    (hX₁ : MemLp X 2 P₁) (hX₂ : MemLp X 2 P₂) :
    variance X (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₂) =
      q * variance X P₁ + (1 - q) * variance X P₂ +
        q * (1 - q) * (∫ ω, X ω ∂P₁ - ∫ ω, X ω ∂P₂) ^ 2 := by
  let P := ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₂
  have : IsProbabilityMeasure P := isProbabilityMeasure_convexCombination P₁ P₂ hq₀ hq₁
  have hXP : MemLp X 2 P :=
    (hX₁.smul_measure ENNReal.ofReal_ne_top).add_measure (hX₂.smul_measure ENNReal.ofReal_ne_top)
  rw [variance_eq_sub hXP, variance_eq_sub hX₁, variance_eq_sub hX₂]
  have h1 := integral_convexCombination P₁ P₂ hq₀ hq₁ (hX₁.integrable one_le_two)
    (hX₂.integrable one_le_two)
  have h2 := integral_convexCombination P₁ P₂ hq₀ hq₁ hX₁.integrable_sq hX₂.integrable_sq
  change ∫ ω, (X ^ 2) ω ∂P - (∫ ω, X ω ∂P) ^ 2 = _
  simp only [Pi.pow_apply] at h2 ⊢; rw [h1, h2]; ring

/-- Concavity of variance (`lem:app:concavity_of_var`, `L2313–2352`). -/
theorem variance_convexCombination_ge (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {X : Ω → ℝ}
    (hX₁ : MemLp X 2 P₁) (hX₂ : MemLp X 2 P₂) :
    q * variance X P₁ + (1 - q) * variance X P₂ ≤
      variance X (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₂) := by
  rw [variance_convexCombination_eq P₁ P₂ hq₀ hq₁ hX₁ hX₂]
  linarith [mul_nonneg (mul_nonneg hq₀ (sub_nonneg.mpr hq₁))
    (sq_nonneg (∫ ω, X ω ∂P₁ - ∫ ω, X ω ∂P₂))]

/-- Quadratic form of `fimAt g π s` at `v` equals `Var[a ↦ ⟪v, g(s, a)⟫_ℝ; π s]` (`L2393–2396`). -/
theorem fimAt_quadratic_eq_variance {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ (fimAt g π s *ᵥ v.ofLp) = variance (fun a ↦ ⟪v, g (s, a)⟫_ℝ) (π s) := by
  have hm_g : Measurable fun a ↦ g (s, a) := hg.comp (measurable_const.prodMk measurable_id)
  have hint_g : Integrable (fun a ↦ g (s, a)) (π s) :=
    Integrable.of_bound hm_g.aestronglyMeasurable 1 (.of_forall fun a ↦ hg_bdd s a)
  have hm_v : Measurable fun a ↦ ⟪v, g (s, a)⟫_ℝ := (innerSL ℝ v).continuous.measurable.comp hm_g
  have hmean : ⟪v, meanFeature g π s⟫_ℝ = ∫ a, ⟪v, g (s, a)⟫_ℝ ∂(π s) := by
    rw [meanFeature_def]; exact ((innerSL ℝ v).integral_comp_comm hint_g).symm
  rw [fimAt_quadratic_eq g hg hg_bdd π s v, variance_eq_integral hm_v.aemeasurable]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only; rw [centeredFeature_def, inner_sub_right, hmean]

end ConcavityOfVariance

/-! ### Measurability, Spectral Bounds, and Integrability of Minimum Eigenvalues -/

section SpectralMeasurabilityAndBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma dotProduct_ofLp_self (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

private def symMatrixOfFn (x : Fin p × Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (x (i, j) + x (j, i)) / 2

private lemma isHermitian_symMatrixOfFn (x : Fin p × Fin p → ℝ) :
    (symMatrixOfFn x).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [symMatrixOfFn, Matrix.transpose_apply, Matrix.of_apply]; ring

private lemma symMatrixOfFn_eq_of_isHermitian {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) : symMatrixOfFn (fun ij ↦ M ij.1 ij.2) = M := by
  have hsym := Matrix.isHermitian_iff_isSymm.mp hM; ext i j
  have hij : M j i = M i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
  rw [symMatrixOfFn, Matrix.of_apply, hij]; ring

private lemma continuous_minEigenvalue_symMatrixOfFn [Nonempty (Fin p)] :
    Continuous (fun x : Fin p × Fin p → ℝ ↦ (isHermitian_symMatrixOfFn x).minEigenvalue) := by
  rw [Metric.continuous_iff]; intro y ε hε
  refine ⟨ε / ((p : ℝ) + 1), div_pos hε (by positivity), fun x hxy ↦ ?_⟩
  have hpt (ij : Fin p × Fin p) : |x ij - y ij| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs, ← Pi.sub_apply]
    exact norm_le_pi_norm (x - y) ij
  have hentry (i j : Fin p) : ‖symMatrixOfFn x i j - symMatrixOfFn y i j‖ ≤ dist x y := by
    rw [Real.norm_eq_abs, show symMatrixOfFn x i j - symMatrixOfFn y i j =
      ((x (i, j) - y (i, j)) + (x (j, i) - y (j, i))) / 2 by simp [symMatrixOfFn]; ring,
      abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [abs_add_le (x (i, j) - y (i, j)) (x (j, i) - y (j, i)), hpt (i, j), hpt (j, i)]
  have hle := (isHermitian_symMatrixOfFn x).abs_minEigenvalue_sub_le_of_entry_le
    (isHermitian_symMatrixOfFn y) hentry
  rw [Fintype.card_fin] at hle; rw [Real.dist_eq]
  calc |(isHermitian_symMatrixOfFn x).minEigenvalue -
          (isHermitian_symMatrixOfFn y).minEigenvalue|
      ≤ (p : ℝ) * dist x y := hle
    _ ≤ (p : ℝ) * (ε / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left hxy.le (Nat.cast_nonneg p)
    _ < ((p : ℝ) + 1) * (ε / ((p : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one (p : ℝ)) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma measurable_minEigenvalue_of_measurable_entry [Nonempty (Fin p)]
    (M : S → Matrix (Fin p) (Fin p) ℝ) (hH : ∀ s, (M s).IsHermitian)
    (hM : ∀ i j, Measurable fun s ↦ M s i j) : Measurable fun s ↦ (hH s).minEigenvalue := by
  have hm_fn : Measurable (fun s : S ↦ fun ij : Fin p × Fin p ↦ M s ij.1 ij.2) :=
    measurable_pi_iff.mpr fun ij ↦ hM ij.1 ij.2
  rw [show (fun s ↦ (hH s).minEigenvalue) = (fun x ↦ (isHermitian_symMatrixOfFn x).minEigenvalue) ∘
      (fun s ↦ fun ij : Fin p × Fin p ↦ M s ij.1 ij.2) from funext fun s ↦
    Matrix.IsHermitian.minEigenvalue_congr (symMatrixOfFn_eq_of_isHermitian (hH s)).symm (hH s) _]
  exact continuous_minEigenvalue_symMatrixOfFn.measurable.comp hm_fn

/-- Entrywise measurability of `s ↦ featureCovAt g π s i j` for a Markov kernel `π`. -/
theorem measurable_featureCovAt_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (π : Kernel S A) [IsMarkovKernel π] (i j : Fin p) :
    Measurable fun s ↦ featureCovAt g π s i j := by
  rw [show (fun s ↦ featureCovAt g π s i j) = fun s ↦ ∫ a, g (s, a) i * g (s, a) j ∂(π s) from
    funext fun s ↦ featureCovAt_apply g π s i j]
  exact ((((EuclideanSpace.proj i).continuous.measurable.comp hg).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp hg)).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := π)).measurable

private lemma measurable_meanFeature_apply (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (k : Fin p) : Measurable fun s ↦ meanFeature g π s k := by
  rw [show (fun s ↦ meanFeature g π s k) = fun s ↦ ∫ a, g (s, a) k ∂(π s) from funext fun s ↦ by
    rw [meanFeature_def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (.of_forall fun a ↦ hg_bdd s a))).symm]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hg).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := π)).measurable

private lemma abs_centeredFeature_mul_le_four (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (a : A) (i j : Fin p) :
    |centeredFeature g π s a i * centeredFeature g π s a j| ≤ 4 := by
  have hca : ‖centeredFeature g π s a‖ ≤ 2 := by
    rw [centeredFeature_def]; exact (norm_sub_le _ _).trans
      ((add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)).trans_eq (by norm_num))
  have hc (k : Fin p) : |centeredFeature g π s a k| ≤ 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (centeredFeature g π s a) k).trans hca
  rw [abs_mul]; nlinarith [hc i, hc j, abs_nonneg (centeredFeature g π s a i),
    abs_nonneg (centeredFeature g π s a j)]

private lemma integrable_centeredFeature_mul (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (i j : Fin p) :
    Integrable (fun a ↦ centeredFeature g π s a i * centeredFeature g π s a j) (π s) := by
  have hm_cf : Measurable fun a ↦ centeredFeature g π s a := by
    rw [show (fun a ↦ centeredFeature g π s a) = fun a ↦ g (s, a) - meanFeature g π s from
      funext (centeredFeature_def g π s)]
    exact (hg.comp (measurable_const.prodMk measurable_id)).sub measurable_const
  refine Integrable.of_bound (((EuclideanSpace.proj i).continuous.measurable.comp hm_cf).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp hm_cf)).aestronglyMeasurable 4
    (.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_centeredFeature_mul_le_four g hg hg_bdd π s a i j

/-- Entrywise measurability of `s ↦ fimAt g π s i j` for bounded measurable `g` and Markov `π`. -/
theorem measurable_fimAt_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (i j : Fin p) :
    Measurable fun s ↦ fimAt g π s i j := by
  rw [show (fun s ↦ fimAt g π s i j) =
    fun s ↦ ∫ a, centeredFeature g π s a i * centeredFeature g π s a j ∂(π s) from
    funext fun s ↦ fimAt_apply g π s i j]
  have hm_cf (k : Fin p) : Measurable fun sa : S × A ↦ centeredFeature g π sa.1 sa.2 k := by
    rw [show (fun sa : S × A ↦ centeredFeature g π sa.1 sa.2 k) =
      fun sa : S × A ↦ g sa k - meanFeature g π sa.1 k from
      funext fun sa ↦ by rw [centeredFeature_def, PiLp.sub_apply]]
    exact ((EuclideanSpace.proj k).continuous.measurable.comp hg).sub
      ((measurable_meanFeature_apply g hg hg_bdd π k).comp measurable_fst)
  exact (((hm_cf i).mul (hm_cf j)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := π)).measurable

/-- Measurability of `s ↦ (isHermitian_fimAt g π s).minEigenvalue`. -/
theorem measurable_minEigenvalue_fimAt [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] :
    Measurable fun s ↦ (isHermitian_fimAt g π s).minEigenvalue :=
  measurable_minEigenvalue_of_measurable_entry (fimAt g π) (isHermitian_fimAt g π)
    (measurable_fimAt_apply g hg hg_bdd π)

/-- Measurability of `s ↦ (isHermitian_featureCovAt g π s).minEigenvalue`. -/
theorem measurable_minEigenvalue_featureCovAt [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (π : Kernel S A) [IsMarkovKernel π] :
    Measurable fun s ↦ (isHermitian_featureCovAt g π s).minEigenvalue :=
  measurable_minEigenvalue_of_measurable_entry (featureCovAt g π) (isHermitian_featureCovAt g π)
    (measurable_featureCovAt_apply g hg π)

/-- Nonnegativity `0 ≤ (isHermitian_fimAt g π s).minEigenvalue` from positive semidefiniteness. -/
theorem minEigenvalue_fimAt_nonneg [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : 0 ≤ (isHermitian_fimAt g π s).minEigenvalue :=
  (isHermitian_fimAt g π s).posSemidef_iff_minEigenvalue_nonneg.mp
    (posSemidef_fimAt g hg hg_bdd π s)

/-- Nonnegativity `0 ≤ (isHermitian_featureCovAt g π s).minEigenvalue`. -/
theorem minEigenvalue_featureCovAt_nonneg [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : 0 ≤ (isHermitian_featureCovAt g π s).minEigenvalue :=
  (isHermitian_featureCovAt g π s).posSemidef_iff_minEigenvalue_nonneg.mp
    (posSemidef_featureCovAt g hg hg_bdd π s)

private lemma dotProduct_eigenvector_eq {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian)
    (i : Fin p) :
    (hM.eigenvectorBasis i).ofLp ⬝ᵥ (M *ᵥ (hM.eigenvectorBasis i).ofLp) = hM.eigenvalues i ∧
      (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
  have h1 : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
    rw [dotProduct_ofLp_self, hM.eigenvectorBasis.norm_eq_one i, one_pow]
  refine ⟨?_, h1⟩; rw [hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, h1, mul_one]

private lemma memLp_inner_feature (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (s : S) (v : EuclideanSpace ℝ (Fin p))
    (ν : Measure A) [IsFiniteMeasure ν] : MemLp (fun a ↦ ⟪v, g (s, a)⟫_ℝ) 2 ν :=
  MemLp.of_bound ((innerSL ℝ v).continuous.measurable.comp
    (hg.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ‖v‖
    (.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hg_bdd s a) (norm_nonneg v)).trans (mul_one ‖v‖).le))

/-- Upper spectral bound `(isHermitian_featureCovAt g π s).maxEigenvalue ≤ 1` under `‖g‖ ≤ 1`. -/
theorem maxEigenvalue_featureCovAt_le_one [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : (isHermitian_featureCovAt g π s).maxEigenvalue ≤ 1 := by
  let hM := isHermitian_featureCovAt g π s
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨hq, _⟩ := dotProduct_eigenvector_eq hM i
  let u := hM.eigenvectorBasis i
  have hu1 : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hmem := memLp_inner_feature g hg hg_bdd s u (π s)
  have hbdd (a : A) : ⟪u, g (s, a)⟫_ℝ ^ 2 ≤ 1 := by
    have habs : |⟪u, g (s, a)⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (le_of_eq hu1) (hg_bdd s a) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
    nlinarith [sq_abs ⟪u, g (s, a)⟫_ℝ, abs_nonneg ⟪u, g (s, a)⟫_ℝ]
  rw [← hi, ← hq, featureCovAt_quadratic_eq g hg hg_bdd π s u]
  exact (integral_mono hmem.integrable_sq (integrable_const 1) hbdd).trans (by simp)

/-- Upper bound `(isHermitian_featureCovAt g π s).minEigenvalue ≤ 1` under `‖g‖ ≤ 1`. -/
theorem minEigenvalue_featureCovAt_le_one [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : (isHermitian_featureCovAt g π s).minEigenvalue ≤ 1 :=
  (isHermitian_featureCovAt g π s).minEigenvalue_le_maxEigenvalue.trans
    (maxEigenvalue_featureCovAt_le_one g hg hg_bdd π s)

/-- Upper spectral bound `(isHermitian_fimAt g π s).maxEigenvalue ≤ 1` under `‖g‖ ≤ 1`. -/
theorem maxEigenvalue_fimAt_le_one [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : (isHermitian_fimAt g π s).maxEigenvalue ≤ 1 := by
  let hG := isHermitian_fimAt g π s
  obtain ⟨i, hi⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨hq, hnorm⟩ := dotProduct_eigenvector_eq hG i
  let u := hG.eigenvectorBasis i
  rw [← hi, ← hq, fimAt_quadratic_eq_variance g hg hg_bdd π s u,
    variance_eq_sub (memLp_inner_feature g hg hg_bdd s u (π s))]
  have hle_cov : (∫ a, ⟪u, g (s, a)⟫_ℝ ^ 2 ∂(π s)) ≤
      (isHermitian_featureCovAt g π s).maxEigenvalue := by
    rw [← featureCovAt_quadratic_eq g hg hg_bdd π s u]
    have hdot := (isHermitian_featureCovAt g π s).dotProduct_le_maxEigenvalue_mul u.ofLp
    rwa [hnorm, mul_one] at hdot
  change (∫ a, ⟪u, g (s, a)⟫_ℝ ^ 2 ∂(π s)) - (∫ a, ⟪u, g (s, a)⟫_ℝ ∂(π s)) ^ 2 ≤ 1
  linarith [maxEigenvalue_featureCovAt_le_one g hg hg_bdd π s,
    sq_nonneg (∫ a, ⟪u, g (s, a)⟫_ℝ ∂(π s))]

/-- Upper bound `(isHermitian_fimAt g π s).minEigenvalue ≤ 1` under `‖g‖ ≤ 1`. -/
theorem minEigenvalue_fimAt_le_one [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : (isHermitian_fimAt g π s).minEigenvalue ≤ 1 :=
  (isHermitian_fimAt g π s).minEigenvalue_le_maxEigenvalue.trans
    (maxEigenvalue_fimAt_le_one g hg hg_bdd π s)

/-- Integrability of `s ↦ (isHermitian_fimAt g π s).minEigenvalue` under any finite measure `ν`. -/
theorem integrable_minEigenvalue_fimAt [Nonempty (Fin p)] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s ↦ (isHermitian_fimAt g π s).minEigenvalue) ν :=
  Integrable.of_bound (measurable_minEigenvalue_fimAt g hg hg_bdd π).aestronglyMeasurable 1
    (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (minEigenvalue_fimAt_nonneg g hg hg_bdd π s)]
      exact minEigenvalue_fimAt_le_one g hg hg_bdd π s)

/-- Integrability of `s ↦ (isHermitian_featureCovAt g π s).minEigenvalue` under finite `ν`. -/
theorem integrable_minEigenvalue_featureCovAt [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s ↦ (isHermitian_featureCovAt g π s).minEigenvalue) ν :=
  Integrable.of_bound (measurable_minEigenvalue_featureCovAt g hg π).aestronglyMeasurable 1
    (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (minEigenvalue_featureCovAt_nonneg g hg hg_bdd π s)]
      exact minEigenvalue_featureCovAt_le_one g hg hg_bdd π s)

/-- Entrywise integrability of `s ↦ fimAt g π s i j` under any finite measure `ν`. -/
theorem integrable_fimAt_apply (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (ν : Measure S)
    [IsFiniteMeasure ν] (i j : Fin p) : Integrable (fun s ↦ fimAt g π s i j) ν := by
  refine Integrable.of_bound (measurable_fimAt_apply g hg hg_bdd π i j).aestronglyMeasurable 4
    (.of_forall fun s ↦ ?_)
  rw [fimAt_apply, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (integrable_centeredFeature_mul g hg hg_bdd π s i j).abs (integrable_const 4)
      fun a ↦ abs_centeredFeature_mul_le_four g hg hg_bdd π s a i j).trans (by simp))

end SpectralMeasurabilityAndBounds

/-! ### Density-Ratio Pointwise and Integrated Spectral Lower Bounds -/

section DensityRatioSpectralBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma mul_minEigenvalue_le_of_dotProduct_le [Nonempty (Fin p)]
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {q : ℝ} (hq : 0 ≤ q)
    (hle : ∀ v : EuclideanSpace ℝ (Fin p),
      q * (v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :
    q * hB.minEigenvalue ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨hqA, hnorm⟩ := dotProduct_eigenvector_eq hA i
  have hB_low := hB.minEigenvalue_mul_dotProduct_le (hA.eigenvectorBasis i).ofLp
  rw [hnorm, mul_one] at hB_low
  exact (mul_le_mul_of_nonneg_left hB_low hq).trans
    ((hle (hA.eigenvectorBasis i)).trans_eq (hqA.trans hi))

/-- If `‖logSoftmaxDensity μ f‖ ≤ R`, then `q = exp(-R - 2 ‖θ'‖)` satisfies `0 < q ≤ 1`. -/
theorem exp_neg_le_one_of_norm_logSoftmaxDensity_le (μ : Measure A) [IsProbabilityMeasure μ]
    {f : BoundedBorelMap (S × A) ℝ} {R : ℝ} (hfR : ‖logSoftmaxDensity μ f‖ ≤ R)
    (θ' : EuclideanSpace ℝ (Fin p)) :
    0 < Real.exp (-R - 2 * ‖θ'‖) ∧ Real.exp (-R - 2 * ‖θ'‖) ≤ 1 :=
  ⟨Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by linarith [(norm_nonneg _).trans hfR, norm_nonneg θ'])⟩

/-- Pointwise density domination `exp(-R - 2 ‖θ'‖) * dπ_{θ'}/dμ ≤ dπ_f/dμ` (`L2376`). -/
theorem mul_softmaxDensity_piTheta_le_softmaxDensity (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {f : BoundedBorelMap (S × A) ℝ} {R : ℝ} (hfR : ‖logSoftmaxDensity μ f‖ ≤ R)
    (θ' : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    Real.exp (-R - 2 * ‖θ'‖) * softmaxDensity μ (featureScore g hg hg_bdd θ') s a ≤
      softmaxDensity μ f s a := by
  have hlow_f : Real.exp (-R) ≤ softmaxDensity μ f s a := by
    rw [← exp_logSoftmaxDensity_eq]; exact Real.exp_le_exp.mpr (neg_le_of_abs_le
      (((logSoftmaxDensity μ f).norm_coe_le_norm (s, a)).trans hfR))
  have hhigh_θ : softmaxDensity μ (featureScore g hg hg_bdd θ') s a ≤ Real.exp (2 * ‖θ'‖) := by
    rw [← exp_logSoftmaxDensity_eq, ← logPiThetaDensity_def]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (((logPiThetaDensity μ g hg hg_bdd θ').norm_coe_le_norm (s, a)).trans
        (norm_logPiThetaDensity_le μ g hg hg_bdd θ')))
  calc Real.exp (-R - 2 * ‖θ'‖) * softmaxDensity μ (featureScore g hg hg_bdd θ') s a
      ≤ Real.exp (-R - 2 * ‖θ'‖) * Real.exp (2 * ‖θ'‖) :=
        mul_le_mul_of_nonneg_left hhigh_θ (Real.exp_pos _).le
    _ = Real.exp (-R) := by rw [← Real.exp_add]; ring_nf
    _ ≤ softmaxDensity μ f s a := hlow_f

/-- Mixture decomposition `π_f(·|s) = q • π_{θ'}(·|s) + (1 - q) • π̄` with `q = exp(-R - 2 ‖θ'‖)`
for a valid probability measure `π̄` (`L2378–2380`). -/
theorem exists_convexCombination_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {f : BoundedBorelMap (S × A) ℝ} {R : ℝ} (hfR : ‖logSoftmaxDensity μ f‖ ≤ R)
    (θ' : EuclideanSpace ℝ (Fin p)) (s : S) :
    ∃ π_bar : Measure A, IsProbabilityMeasure π_bar ∧ softmaxPolicy μ f s =
      ENNReal.ofReal (Real.exp (-R - 2 * ‖θ'‖)) • piTheta μ g hg hg_bdd θ' s +
        ENNReal.ofReal (1 - Real.exp (-R - 2 * ‖θ'‖)) • π_bar := by
  set q := Real.exp (-R - 2 * ‖θ'‖)
  let f' := featureScore g hg hg_bdd θ'
  obtain ⟨hq₀, hq₁⟩ : 0 < q ∧ q ≤ 1 := exp_neg_le_one_of_norm_logSoftmaxDensity_le μ hfR θ'
  rcases lt_or_eq_of_le hq₁ with hq_lt | hq_eq
  · have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    let d_bar : A → ℝ := fun a ↦ (1 - q)⁻¹ * (softmaxDensity μ f s a - q * softmaxDensity μ f' s a)
    have hd_meas : Measurable d_bar :=
      (((measurable_softmaxDensity μ f).comp (measurable_const.prodMk measurable_id)).sub
        (((measurable_softmaxDensity μ f').comp (measurable_const.prodMk measurable_id)).const_mul
          q)).const_mul (1 - q)⁻¹
    have hd_nn (a : A) : 0 ≤ d_bar a := mul_nonneg (inv_nonneg.mpr h1q_pos.le)
      (sub_nonneg.mpr (mul_softmaxDensity_piTheta_le_softmaxDensity μ g hg hg_bdd hfR θ' s a))
    have hd_int : Integrable d_bar μ :=
      ((integrable_softmaxDensity μ f s).sub
        ((integrable_softmaxDensity μ f' s).const_mul q)).const_mul (1 - q)⁻¹
    have hd_one : ∫ a, d_bar a ∂μ = 1 := by
      dsimp only [d_bar]
      rw [integral_const_mul, integral_sub (integrable_softmaxDensity μ f s)
          ((integrable_softmaxDensity μ f' s).const_mul q), integral_const_mul,
        integral_softmaxDensity, integral_softmaxDensity, mul_one, inv_mul_cancel₀ h1q_pos.ne']
    let π_bar : Measure A := μ.withDensity (fun a ↦ ENNReal.ofReal (d_bar a))
    have hπ_prob : IsProbabilityMeasure π_bar := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hd_int (.of_forall hd_nn), hd_one,
        ENNReal.ofReal_one]⟩
    refine ⟨π_bar, hπ_prob, ?_⟩
    rw [piTheta_def, softmaxPolicy_apply, softmaxPolicy_apply]; dsimp only [π_bar]
    have hm_f' : Measurable fun a ↦ ENNReal.ofReal (softmaxDensity μ f' s a) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_softmaxDensity μ f').comp (measurable_const.prodMk measurable_id))
    have hm_dbar : Measurable fun a ↦ ENNReal.ofReal (d_bar a) :=
      ENNReal.measurable_ofReal.comp hd_meas
    rw [← withDensity_smul _ hm_f', ← withDensity_smul _ hm_dbar,
      ← withDensity_add_left (hm_f'.const_smul _)]
    congr 1; ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hq₀.le, ← ENNReal.ofReal_mul h1q_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg hq₀.le (softmaxDensity_pos μ f' s a).le)
        (mul_nonneg h1q_pos.le (hd_nn a))]
    congr 1; dsimp only [d_bar]
    rw [← mul_assoc, mul_inv_cancel₀ h1q_pos.ne', one_mul, add_sub_cancel]
  · refine ⟨μ, inferInstance, ?_⟩
    have hexp0 : -R - 2 * ‖θ'‖ = 0 := by
      have hlog := congrArg Real.log (hq_eq : Real.exp (-R - 2 * ‖θ'‖) = 1)
      rwa [Real.log_exp, Real.log_one] at hlog
    have hR0 : R = 0 := by linarith [norm_nonneg (logSoftmaxDensity μ f), hfR, norm_nonneg θ']
    have hθ_eq : θ' = 0 := norm_eq_zero.mp (by linarith)
    rw [hq_eq, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_smul, zero_smul, add_zero,
      piTheta_def, softmaxPolicy_apply, softmaxPolicy_apply]
    congr 1; ext a
    have hdens_f : softmaxDensity μ f s a = 1 := by
      rw [← exp_logSoftmaxDensity_eq, abs_nonpos_iff.mp
        (((logSoftmaxDensity μ f).norm_coe_le_norm (s, a)).trans (hfR.trans_eq hR0)), Real.exp_zero]
    have hpart : softmaxPartition μ f' s = 1 := by
      dsimp only [f']; simp [softmaxPartition_def, hθ_eq]
    rw [hdens_f, softmaxDensity_def, hpart]; simp [hθ_eq]

/-- Pointwise FIM spectral lower bound (`L2399–2404`) when `‖logSoftmaxDensity μ f‖ ≤ R`. -/
theorem minEigenvalue_fimAt_softmaxPolicy_ge [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {f : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hfR : ‖logSoftmaxDensity μ f‖ ≤ R) (θ' : EuclideanSpace ℝ (Fin p)) (s : S) :
    Real.exp (-R - 2 * ‖θ'‖) * (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ≤
      (isHermitian_fimAt g (softmaxPolicy μ f) s).minEigenvalue := by
  set q := Real.exp (-R - 2 * ‖θ'‖)
  obtain ⟨hq₀, hq₁⟩ : 0 < q ∧ q ≤ 1 := exp_neg_le_one_of_norm_logSoftmaxDensity_le μ hfR θ'
  obtain ⟨π_bar, hπ_bar, hconv⟩ := exists_convexCombination_softmaxPolicy μ g hg hg_bdd hfR θ' s
  refine mul_minEigenvalue_le_of_dotProduct_le (isHermitian_fimAt g (softmaxPolicy μ f) s)
    (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ') s) hq₀.le fun v ↦ ?_
  rw [fimAt_quadratic_eq_variance g hg hg_bdd (softmaxPolicy μ f) s v,
    fimAt_quadratic_eq_variance g hg hg_bdd (piTheta μ g hg hg_bdd θ') s v, hconv]
  have hconc := variance_convexCombination_ge (piTheta μ g hg hg_bdd θ' s) π_bar hq₀.le hq₁
    (memLp_inner_feature g hg hg_bdd s v _) (memLp_inner_feature g hg hg_bdd s v π_bar)
  linarith [mul_nonneg (sub_nonneg.mpr hq₁) (variance_nonneg (fun a ↦ ⟪v, g (s, a)⟫_ℝ) π_bar)]

/-- Integrated FIM spectral lower bound (`lemapp:mdp:lower_bound_log_density`, `L2359–2410`). -/
theorem integral_minEigenvalue_fimAt_ge [Nonempty (Fin p)] (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {f : BoundedBorelMap (S × A) ℝ} {R : ℝ} (hfR : ‖logSoftmaxDensity μ f‖ ≤ R)
    (θ' : EuclideanSpace ℝ (Fin p)) (ν : Measure S) [IsFiniteMeasure ν] :
    Real.exp (-R - 2 * ‖θ'‖) *
        ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ∂ν ≤
      ∫ s, (isHermitian_fimAt g (softmaxPolicy μ f) s).minEigenvalue ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono
    ((integrable_minEigenvalue_fimAt g hg hg_bdd (piTheta μ g hg hg_bdd θ') ν).const_mul _)
    (integrable_minEigenvalue_fimAt g hg hg_bdd (softmaxPolicy μ f) ν)
    (minEigenvalue_fimAt_softmaxPolicy_ge μ g hg hg_bdd hfR θ')

/-- Pointwise `paramBall` specialization of `minEigenvalue_fimAt_softmaxPolicy_ge`. -/
theorem minEigenvalue_fimAt_piTheta_ge_of_mem_paramBall [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)} {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (θ' : EuclideanSpace ℝ (Fin p)) (s : S) :
    Real.exp (-R - 2 * ‖θ'‖) * (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ≤
      (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue := by
  rw [mem_paramBall_iff, logPiThetaDensity_def] at hθR
  exact (minEigenvalue_fimAt_softmaxPolicy_ge μ g hg hg_bdd hθR θ' s).trans_eq
    (Matrix.IsHermitian.minEigenvalue_congr (by rw [piTheta_def]) _ _)

/-- Integrated `paramBall` specialization of `integral_minEigenvalue_fimAt_ge`. -/
theorem integral_minEigenvalue_fimAt_piTheta_ge [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)} {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (θ' : EuclideanSpace ℝ (Fin p))
    (ν : Measure S) [IsFiniteMeasure ν] :
    Real.exp (-R - 2 * ‖θ'‖) *
        ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ∂ν ≤
      ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue ∂ν := by
  rw [mem_paramBall_iff, logPiThetaDensity_def] at hθR
  exact (integral_minEigenvalue_fimAt_ge μ g hg hg_bdd hθR θ' ν).trans_eq
    (integral_congr_ae (.of_forall fun s ↦
      Matrix.IsHermitian.minEigenvalue_congr (by rw [piTheta_def]) _ _))

/-- Pointwise spectral lower bound on `featureCovAt` (`L2439–2444`). -/
theorem minEigenvalue_featureCovAt_softmaxPolicy_ge [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {f : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hfR : ‖logSoftmaxDensity μ f‖ ≤ R) (θ' : EuclideanSpace ℝ (Fin p)) (s : S) :
    Real.exp (-R - 2 * ‖θ'‖) *
        (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ≤
      (isHermitian_featureCovAt g (softmaxPolicy μ f) s).minEigenvalue := by
  let f' := featureScore g hg hg_bdd θ'
  refine mul_minEigenvalue_le_of_dotProduct_le (isHermitian_featureCovAt g (softmaxPolicy μ f) s)
    (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ') s) (Real.exp_pos _).le fun v ↦ ?_
  rw [featureCovAt_quadratic_eq g hg hg_bdd (softmaxPolicy μ f) s v,
    featureCovAt_quadratic_eq g hg hg_bdd (piTheta μ g hg hg_bdd θ') s v,
    piTheta_def, integral_softmaxPolicy, integral_softmaxPolicy, ← integral_const_mul]
  have hm_sq : Measurable fun a ↦ ⟪v, g (s, a)⟫_ℝ ^ 2 :=
    ((innerSL ℝ v).continuous.measurable.comp
      (hg.comp (measurable_const.prodMk measurable_id))).pow_const 2
  have hbdd_sq (a : A) : ‖⟪v, g (s, a)⟫_ℝ ^ 2‖ ≤ ‖v‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |⟪v, g (s, a)⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hg_bdd s a) (norm_nonneg v)).trans (mul_one ‖v‖).le)
    gcongr
  have hint (h : BoundedBorelMap (S × A) ℝ) :
      Integrable (fun a ↦ softmaxDensity μ h s a • ⟪v, g (s, a)⟫_ℝ ^ 2) μ :=
    ((integrable_softmaxDensity μ h s).bdd_mul hm_sq.aestronglyMeasurable
      (.of_forall hbdd_sq)).congr (.of_forall fun _ ↦ mul_comm _ _)
  refine integral_mono ((hint f').const_mul _) (hint f) fun a ↦ ?_
  dsimp only [smul_eq_mul]; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_softmaxDensity_piTheta_le_softmaxDensity μ g hg hg_bdd hfR θ' s a) (sq_nonneg _)

/-- Integrated second-moment spectral lower bound
(`lem:app:mdp:lower_bound_log_density_simplex`, `L2412–2445`). -/
theorem integral_minEigenvalue_featureCovAt_ge [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {f : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hfR : ‖logSoftmaxDensity μ f‖ ≤ R) (θ' : EuclideanSpace ℝ (Fin p))
    (ν : Measure S) [IsFiniteMeasure ν] :
    Real.exp (-R - 2 * ‖θ'‖) *
        ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ∂ν ≤
      ∫ s, (isHermitian_featureCovAt g (softmaxPolicy μ f) s).minEigenvalue ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono
    ((integrable_minEigenvalue_featureCovAt g hg hg_bdd (piTheta μ g hg hg_bdd θ') ν).const_mul _)
    (integrable_minEigenvalue_featureCovAt g hg hg_bdd (softmaxPolicy μ f) ν)
    (minEigenvalue_featureCovAt_softmaxPolicy_ge μ g hg hg_bdd hfR θ')

/-- Pointwise `paramBall` specialization of `minEigenvalue_featureCovAt_softmaxPolicy_ge`. -/
theorem minEigenvalue_featureCovAt_piTheta_ge_of_mem_paramBall [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)} {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (θ' : EuclideanSpace ℝ (Fin p)) (s : S) :
    Real.exp (-R - 2 * ‖θ'‖) *
        (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ≤
      (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue := by
  rw [mem_paramBall_iff, logPiThetaDensity_def] at hθR
  exact (minEigenvalue_featureCovAt_softmaxPolicy_ge μ g hg hg_bdd hθR θ' s).trans_eq
    (Matrix.IsHermitian.minEigenvalue_congr (by rw [piTheta_def]) _ _)

/-- Integrated `paramBall` specialization of `integral_minEigenvalue_featureCovAt_ge` (`L1533`). -/
theorem integral_minEigenvalue_featureCovAt_piTheta_ge [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)} {R : ℝ}
    (hθR : θ ∈ paramBall μ g hg hg_bdd R) (θ' : EuclideanSpace ℝ (Fin p))
    (ν : Measure S) [IsFiniteMeasure ν] :
    Real.exp (-R - 2 * ‖θ'‖) *
        ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ') s).minEigenvalue ∂ν ≤
      ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue ∂ν := by
  rw [mem_paramBall_iff, logPiThetaDensity_def] at hθR
  exact (integral_minEigenvalue_featureCovAt_ge μ g hg hg_bdd hθR θ' ν).trans_eq
    (integral_congr_ae (.of_forall fun s ↦
      Matrix.IsHermitian.minEigenvalue_congr (by rw [piTheta_def]) _ _))

end DensityRatioSpectralBounds

/-! ### Simplex Singularity, Rank-One Interlacing, and FIM Coercivity -/

section SimplexSingularityAndInterlacing

section SimplexSingularity

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Under simplex features `∑ i, g(s, a) i = 1`, `⟪meanFeature g π s, onesVec p⟫ = 1` (`L2453`). -/
theorem inner_meanFeature_onesVec (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1) : ⟪meanFeature g π s, onesVec p⟫_ℝ = 1 := by
  have hint : Integrable (fun a ↦ g (s, a)) (π s) :=
    Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun a ↦ hg_bdd s a)
  rw [real_inner_comm, meanFeature_def]
  change (innerSL ℝ (onesVec p)) (∫ a, g (s, a) ∂(π s)) = 1
  rw [← (innerSL ℝ (onesVec p)).integral_comp_comm hint,
    show (fun a ↦ (innerSL ℝ (onesVec p)) (g (s, a))) = fun _ ↦ (1 : ℝ) from funext fun a ↦ by
      change ⟪onesVec p, g (s, a)⟫_ℝ = 1; rw [inner_onesVec_left, hg_sum a]]
  simp

/-- Under `∑ i, g(s, a) i = 1`, every centered feature vector is orthogonal to `onesVec p`. -/
theorem inner_centeredFeature_onesVec (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1) (a : A) :
    ⟪centeredFeature g π s a, onesVec p⟫_ℝ = 0 := by
  rw [centeredFeature_def, inner_sub_left, inner_onesVec_right, hg_sum a,
    inner_meanFeature_onesVec g hg hg_bdd π s hg_sum, sub_self]

/-- Repaired `prp:app:mdp:singularity_of_fim_mdp_simplex` (`L2448–2459`), kernel action. -/
theorem fimAt_mulVec_onesVec_eq_zero (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1) : fimAt g π s *ᵥ (onesVec p).ofLp = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, fimAt_apply, onesVec_apply p, mul_one, Pi.zero_apply]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_centeredFeature_mul g hg hg_bdd π s i j,
    show (fun a ↦ ∑ j : Fin p, centeredFeature g π s a i * centeredFeature g π s a j) =
      fun _ ↦ (0 : ℝ) from funext fun a ↦ by
      rw [← Finset.mul_sum, ← inner_onesVec_right,
        inner_centeredFeature_onesVec g hg hg_bdd π s hg_sum a, mul_zero], integral_zero]

/-- Repaired `prp:app:mdp:singularity_of_fim_mdp_simplex` (`L2448–2459`), minimum eigenvalue. -/
theorem minEigenvalue_fimAt_eq_zero_of_simplex [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1) :
    (isHermitian_fimAt g π s).minEigenvalue = 0 := by
  refine le_antisymm ?_ (minEigenvalue_fimAt_nonneg g hg hg_bdd π s)
  have hlow := (isHermitian_fimAt g π s).minEigenvalue_mul_dotProduct_le (onesVec p).ofLp
  rw [fimAt_mulVec_onesVec_eq_zero g hg hg_bdd π s hg_sum, dotProduct_zero,
    dotProduct_ofLp_self, norm_sq_onesVec] at hlow
  exact nonpos_of_mul_nonpos_left hlow
    (by rw [← Fintype.card_fin p]; exact Nat.cast_pos.mpr Fintype.card_pos)

end SimplexSingularity

section RankOneInterlacing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rank-one symmetric eigenvalue interlacing in decreasing order
(`thm:app:bandit:Eigenvalue_Interlacing`, `L2462–2468`). -/
theorem eigenvalues₀_interlaces_add_vecMulVec {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (x : n → ℝ) (hA : (B + Matrix.vecMulVec x x).IsHermitian) :
    (∀ i : Fin (Fintype.card n), hB.eigenvalues₀ i ≤ hA.eigenvalues₀ i) ∧
      (∀ {k : ℕ} (hk : k + 1 < Fintype.card n),
        hA.eigenvalues₀ ⟨k + 1, hk⟩ ≤ hB.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hC_psd : (Matrix.vecMulVec x x).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by
        simp [Matrix.vecMulVec_apply, mul_comm]), fun y ↦ ?_⟩
    rw [star_trivial, show y ⬝ᵥ (Matrix.vecMulVec x x *ᵥ y) = (x ⬝ᵥ y) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact sq_nonneg _
  have hC := hC_psd.isHermitian
  refine ⟨fun i ↦ ?_, fun {k} hk ↦ ?_⟩
  · let j : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos⟩
    have hadd := hB.le_eigenvalues₀_add hC (i := i) (j := j) (k := i) (by dsimp [j]; omega)
    have heq : (hB.add hC).eigenvalues₀ i = hA.eigenvalues₀ i := rfl
    linarith [hC_psd.eigenvalues₀_nonneg j]
  · have hrank : (B + Matrix.vecMulVec x x - B).rank ≤ 1 := by
      rw [add_sub_cancel_left, Matrix.rank_le_iff_exists_eq_mul]
      exact ⟨Matrix.of fun i (_ : Fin 1) ↦ x i, Matrix.of fun (_ : Fin 1) j ↦ x j,
        Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Matrix.vecMulVec_apply]⟩
    exact hA.eigenvalues₀_le_of_rank_sub_le hB hrank
      (i := ⟨k, Nat.lt_of_succ_lt hk⟩) (k := ⟨k + 1, hk⟩) le_rfl

/-- Rank-one symmetric eigenvalue interlacing in ascending order (`eigenvaluesInc`). -/
theorem eigenvaluesInc_interlaces_add_vecMulVec {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (x : n → ℝ) (hA : (B + Matrix.vecMulVec x x).IsHermitian) :
    (∀ i : Fin (Fintype.card n), hB.eigenvaluesInc i ≤ hA.eigenvaluesInc i) ∧
      (∀ {k : ℕ} (hk : k + 1 < Fintype.card n),
        hA.eigenvaluesInc ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ hB.eigenvaluesInc ⟨k + 1, hk⟩) := by
  obtain ⟨hlow, hshift⟩ := eigenvalues₀_interlaces_add_vecMulVec hB x hA
  refine ⟨fun i ↦ ?_, fun {k} hk ↦ ?_⟩
  · rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact hlow i.rev
  · rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    let m : ℕ := Fintype.card n - 2 - k
    have hm : m + 1 < Fintype.card n := by dsimp [m]; omega
    rw [show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (Fintype.card n)).rev = ⟨m + 1, hm⟩ from
        Fin.ext (by simp only [Fin.val_rev]; dsimp [m]; omega),
      show (⟨k + 1, hk⟩ : Fin (Fintype.card n)).rev = ⟨m, Nat.lt_of_succ_lt hm⟩ from
        Fin.ext (by simp only [Fin.val_rev]; dsimp [m]; omega)]
    exact hshift hm

end RankOneInterlacing

section SimplexCoercivity

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Under `∀ a, ∑ i, g(s, a) i = 1`, `fimAt g π s` acts identically on `y` and `perpOnes p y`. -/
theorem fimAt_mulVec_eq_perpOnes (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] (s : S)
    (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1) (y : EuclideanSpace ℝ (Fin p)) :
    fimAt g π s *ᵥ y.ofLp = fimAt g π s *ᵥ (perpOnes p y).ofLp := by
  rw [show (perpOnes p y).ofLp = y.ofLp - ((p : ℝ)⁻¹ * ⟪y, onesVec p⟫_ℝ) • (onesVec p).ofLp by
      rw [perpOnes_def, WithLp.ofLp_sub, WithLp.ofLp_smul],
    Matrix.mulVec_sub, Matrix.mulVec_smul, fimAt_mulVec_onesVec_eq_zero g hg hg_bdd π s hg_sum,
    smul_zero, sub_zero]

private lemma linearIndependent_pair_of_dotProduct_eq_zero {u₁ u₂ : Fin p → ℝ}
    (hu₁ : 0 < u₁ ⬝ᵥ u₁) (hu₂ : 0 < u₂ ⬝ᵥ u₂) (horth : u₁ ⬝ᵥ u₂ = 0) :
    LinearIndependent ℝ ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc0 : c 0 = 0 := by
    have h0 : (c 0 • u₁ + c 1 • u₂) ⬝ᵥ u₁ = 0 := by rw [hc, zero_dotProduct]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm u₂ u₁, horth,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hu₁.ne'
  have hc1 : c 1 = 0 := by
    have h1 : (c 0 • u₁ + c 1 • u₂) ⬝ᵥ u₂ = 0 := by rw [hc, zero_dotProduct]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, horth,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hu₂.ne'
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- Quadratic-form coercivity of `fimAt` on `perpOnes p y` under simplex features
(`cor:app:mdp:spectrum_of_fim`, `L2472–2520`). -/
theorem minEigenvalue_featureCovAt_mul_norm_sq_perpOnes_le [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (y : EuclideanSpace ℝ (Fin p)) :
    (isHermitian_featureCovAt g π s).minEigenvalue * ‖perpOnes p y‖ ^ 2 ≤
      (perpOnes p y).ofLp ⬝ᵥ (fimAt g π s *ᵥ (perpOnes p y).ofLp) := by
  let w := perpOnes p y
  by_cases hw0 : w = 0
  · simp [w, hw0]
  · let u₁ : Fin p → ℝ := (onesVec p).ofLp
    let u₂ : Fin p → ℝ := w.ofLp
    have hu₁_pos : 0 < u₁ ⬝ᵥ u₁ := by
      rw [dotProduct_ofLp_self, norm_sq_onesVec, ← Fintype.card_fin p]
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hu₂_sq : u₂ ⬝ᵥ u₂ = ‖w‖ ^ 2 := dotProduct_ofLp_self w
    have hu₂_ne : u₂ ≠ 0 := fun h ↦ hw0 (WithLp.ofLp_injective 2 h)
    have hu₂_pos : 0 < u₂ ⬝ᵥ u₂ := hu₂_sq ▸ sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have horth : u₁ ⬝ᵥ u₂ = 0 := by
      simpa only [u₁, u₂, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        mul_comm] using inner_onesVec_perpOnes y
    have hli := linearIndependent_pair_of_dotProduct_eq_zero hu₁_pos hu₂_pos horth
    have hrange : Set.range ![u₁, u₂] = ({u₁, u₂} : Set (Fin p → ℝ)) := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    let F : Submodule ℝ (Fin p → ℝ) := Submodule.span ℝ {u₁, u₂}
    have hF_dim : Module.finrank ℝ F = 2 := by
      change Module.finrank ℝ (Submodule.span ℝ {u₁, u₂}) = 2
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    have hcard_gt : 1 < Fintype.card (Fin p) := by
      have hle := Submodule.finrank_le F; rw [hF_dim, Module.finrank_pi] at hle; omega
    let G := fimAt g π s
    have hG := isHermitian_fimAt g π s
    have hGu₁ : G *ᵥ u₁ = 0 := fimAt_mulVec_onesVec_eq_zero g hg hg_bdd π s hg_sum
    have hu₁Gu₂ : u₁ ⬝ᵥ (G *ᵥ u₂) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_fimAt g π s).eq,
        hGu₁, zero_dotProduct]
    have hR_nn : 0 ≤ Matrix.rayleighQuotient G u₂ := by
      rw [Matrix.rayleighQuotient_def]
      have hpsd_u₂ :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_fimAt g hg hg_bdd π s)).2 u₂
      rw [star_trivial] at hpsd_u₂; exact div_nonneg hpsd_u₂ hu₂_pos.le
    have hF_sup : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient G) F ≤
        Matrix.rayleighQuotient G u₂ := by
      rw [Matrix.subspaceSupNonZero_def]
      refine csSup_le ⟨_, u₂, Submodule.subset_span (by simp), hu₂_ne, rfl⟩
        fun _ ⟨z, hzF, hz0, hr⟩ ↦ ?_
      rw [← hr, Matrix.rayleighQuotient_le_iff hz0]
      obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hzF
      have hzGz : (c₀ • u₁ + c₁ • u₂) ⬝ᵥ (G *ᵥ (c₀ • u₁ + c₁ • u₂)) =
          c₁ ^ 2 * (u₂ ⬝ᵥ (G *ᵥ u₂)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hGu₁, smul_zero, zero_add,
          add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          hu₁Gu₂, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      have hzz : (c₀ • u₁ + c₁ • u₂) ⬝ᵥ (c₀ • u₁ + c₁ • u₂) =
          c₀ ^ 2 * (u₁ ⬝ᵥ u₁) + c₁ ^ 2 * (u₂ ⬝ᵥ u₂) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_comm u₂ u₁, horth, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [hzGz, hzz, show u₂ ⬝ᵥ (G *ᵥ u₂) = Matrix.rayleighQuotient G u₂ * (u₂ ⬝ᵥ u₂) by
        rw [Matrix.rayleighQuotient_def, div_mul_cancel₀ _ hu₂_pos.ne']]
      linarith [mul_nonneg hR_nn (mul_nonneg (sq_nonneg c₀) hu₁_pos.le)]
    have hbdd_mm : BddBelow {r : ℝ | ∃ H : Submodule ℝ (Fin p → ℝ),
        Module.finrank ℝ H = 2 ∧ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient G) H = r} := by
      refine ⟨hG.minEigenvalue, fun _ ⟨H, hH2, hr⟩ ↦ ?_⟩
      rw [← hr, Matrix.subspaceSupNonZero_def, Matrix.IsHermitian.minEigenvalue_def]
      obtain ⟨x, hxH, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot : H = ⊥ ↦ by rw [hbot, finrank_bot] at hH2; omega)
      exact (hG.eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
        (le_csSup (hG.bddAbove_rayleighQuotient H) ⟨x, hxH, hx0, rfl⟩)
    have hCF : hG.eigenvaluesInc ⟨1, hcard_gt⟩ ≤ Matrix.rayleighQuotient G u₂ := by
      rw [hG.eigenvaluesInc_eq_minMaxFunctional ⟨1, hcard_gt⟩, Matrix.minMaxFunctional_def]
      exact (csInf_le hbdd_mm ⟨F, hF_dim, rfl⟩).trans hF_sup
    have hcov_eq := featureCovAt_eq_fimAt_add_vecMulVec g hg hg_bdd π s
    have hcov_H : (G + Matrix.vecMulVec (meanFeature g π s).ofLp
        (meanFeature g π s).ofLp).IsHermitian := hcov_eq ▸ isHermitian_featureCovAt g π s
    have hcov_min : (isHermitian_featureCovAt g π s).minEigenvalue ≤
        hG.eigenvaluesInc ⟨1, hcard_gt⟩ := by
      rw [Matrix.IsHermitian.minEigenvalue_congr hcov_eq (isHermitian_featureCovAt g π s) hcov_H,
        Matrix.IsHermitian.minEigenvalue_def]
      exact (eigenvaluesInc_interlaces_add_vecMulVec hG (meanFeature g π s).ofLp hcov_H).2 hcard_gt
    have hray := hcov_min.trans hCF
    rwa [Matrix.le_rayleighQuotient_iff hu₂_ne, hu₂_sq] at hray

private lemma mul_norm_le_norm_of_dotProduct_ge {w : EuclideanSpace ℝ (Fin p)} {v : Fin p → ℝ}
    {c : ℝ} (h : c * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ v) :
    c * ‖w‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ := by
  by_cases hw : w = 0
  · simp [hw]
  · have hcs : w.ofLp ⬝ᵥ v ≤ ‖w‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ := by
      rw [show w.ofLp ⬝ᵥ v = ⟪w, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))⟫_ℝ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]]
      exact real_inner_le_norm w _
    exact le_of_mul_le_mul_left (by
      calc ‖w‖ * (c * ‖w‖) = c * ‖w‖ ^ 2 := by ring
        _ ≤ w.ofLp ⬝ᵥ v := h
        _ ≤ ‖w‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ := hcs) (norm_pos_iff.mpr hw)

/-- Operator-norm coercivity of `fimAt` on `perpOnes p y` under simplex features. -/
theorem minEigenvalue_featureCovAt_mul_norm_perpOnes_le_norm_fimAt_mulVec [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (y : EuclideanSpace ℝ (Fin p)) :
    (isHermitian_featureCovAt g π s).minEigenvalue * ‖perpOnes p y‖ ≤
      ‖(WithLp.toLp 2 (fimAt g π s *ᵥ (perpOnes p y).ofLp) : EuclideanSpace ℝ (Fin p))‖ :=
  mul_norm_le_norm_of_dotProduct_ge
    (minEigenvalue_featureCovAt_mul_norm_sq_perpOnes_le g hg hg_bdd π s hg_sum y)

/-- Repaired `cor:app:mdp:spectrum_of_fim` (`L2472–2520`): `λ_min(Σ) ‖y_⊥‖ ≤ ‖G^π(s) y‖_2`. -/
theorem minEigenvalue_featureCovAt_mul_norm_perpOnes_le [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (s : S) (hg_sum : ∀ a, ∑ i : Fin p, g (s, a) i = 1)
    (y : EuclideanSpace ℝ (Fin p)) :
    (isHermitian_featureCovAt g π s).minEigenvalue * ‖perpOnes p y‖ ≤
      ‖(WithLp.toLp 2 (fimAt g π s *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin p))‖ := by
  rw [fimAt_mulVec_eq_perpOnes g hg hg_bdd π s hg_sum y]
  exact minEigenvalue_featureCovAt_mul_norm_perpOnes_le_norm_fimAt_mulVec g hg hg_bdd π s hg_sum y

/-- Symmetry of the integrated Fisher information matrix `fimRho`. -/
theorem isSymm_fimRho (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) [IsMarkovKernel π] :
    (fimRho P γ ρ g π).IsSymm :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, fimRho_apply]
    exact integral_congr_ae (.of_forall fun s ↦ congrFun (congrFun (isSymm_fimAt g π s).eq i) j)

/-- Hermiticity of the integrated Fisher information matrix `fimRho`. -/
theorem isHermitian_fimRho (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (π : Kernel S A) [IsMarkovKernel π] :
    (fimRho P γ ρ g π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_fimRho P γ ρ g π)

private lemma integrable_dotProduct_fimAt_mulVec (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (ν : Measure S) [IsFiniteMeasure ν] (u v : Fin p → ℝ) :
    Integrable (fun s ↦ u ⬝ᵥ (fimAt g π s *ᵥ v)) ν := by
  rw [show (fun s ↦ u ⬝ᵥ (fimAt g π s *ᵥ v)) =
    fun s ↦ ∑ i : Fin p, ∑ j : Fin p, u i * fimAt g π s i j * v j from
    funext fun _ ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_fimAt_apply g hg hg_bdd π ν i j).const_mul (u i)).mul_const (v j)

/-- Bilinear form of `fimRho` equals the occupancy integral of the bilinear form of `fimAt`. -/
theorem fimRho_dotProduct_mulVec_eq (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (u v : Fin p → ℝ) :
    u ⬝ᵥ (fimRho P γ ρ g π *ᵥ v) =
      ∫ s, (u ⬝ᵥ (fimAt g π s *ᵥ v)) ∂(occupancyMeasure P γ ρ π) := by
  have : IsProbabilityMeasure (occupancyMeasure P γ ρ π) :=
    isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  have hint (i j : Fin p) :
      Integrable (fun s ↦ u i * fimAt g π s i j * v j) (occupancyMeasure P γ ρ π) :=
    ((integrable_fimAt_apply g hg hg_bdd π _ i j).const_mul (u i)).mul_const (v j)
  have h1 : u ⬝ᵥ (fimRho P γ ρ g π *ᵥ v) = ∑ i : Fin p, ∑ j : Fin p,
      ∫ s, u i * fimAt g π s i j * v j ∂(occupancyMeasure P γ ρ π) := by
    simp only [dotProduct, Matrix.mulVec, fimRho_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [h1]; simp only [← integral_finsetSum _ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `fimRho` (`L1473–1478`). -/
theorem posSemidef_fimRho (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ] (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π] :
    (fimRho P γ ρ g π).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_fimRho P γ ρ g π, fun x ↦ ?_⟩
  rw [star_trivial, fimRho_dotProduct_mulVec_eq P hγ₀ hγ₁ ρ g hg hg_bdd π x x]
  refine integral_nonneg fun s ↦ ?_
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_fimAt g hg hg_bdd π s)).2 x
  rwa [star_trivial] at h

/-- Integrated affine quadratic coercivity of `fimRho`. -/
theorem fimRho_quadratic_ge_affine [Nonempty (Fin p)] (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (v : EuclideanSpace ℝ (Fin p)) :
    (∫ s, (isHermitian_fimAt g π s).minEigenvalue ∂(occupancyMeasure P γ ρ π)) * ‖v‖ ^ 2 ≤
      v.ofLp ⬝ᵥ (fimRho P γ ρ g π *ᵥ v.ofLp) := by
  let ν := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure ν := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  rw [fimRho_dotProduct_mulVec_eq P hγ₀ hγ₁ ρ g hg hg_bdd π v.ofLp v.ofLp, ← integral_mul_const]
  refine integral_mono ((integrable_minEigenvalue_fimAt g hg hg_bdd π ν).mul_const _)
    (integrable_dotProduct_fimAt_mulVec g hg hg_bdd π ν v.ofLp v.ofLp) fun s ↦ ?_
  rw [← dotProduct_ofLp_self v]
  exact (isHermitian_fimAt g π s).minEigenvalue_mul_dotProduct_le v.ofLp

/-- Integrated affine operator-norm coercivity of `fimRho` (`L1132–1135`). -/
theorem norm_fimRho_mulVec_ge_affine [Nonempty (Fin p)] (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] (v : EuclideanSpace ℝ (Fin p)) :
    (∫ s, (isHermitian_fimAt g π s).minEigenvalue ∂(occupancyMeasure P γ ρ π)) * ‖v‖ ≤
      ‖(WithLp.toLp 2 (fimRho P γ ρ g π *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin p))‖ :=
  mul_norm_le_norm_of_dotProduct_ge (fimRho_quadratic_ge_affine P hγ₀ hγ₁ ρ g hg hg_bdd π v)

/-- Under global simplex features `∀ s a, ∑ i, g(s, a) i = 1`, `fimRho` annihilates `onesVec p`. -/
theorem fimRho_mulVec_onesVec_eq_zero (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1) (π : Kernel S A) [IsMarkovKernel π] :
    fimRho P γ ρ g π *ᵥ (onesVec p).ofLp = 0 := by
  let ν := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure ν := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  ext i
  simp only [Matrix.mulVec, dotProduct, fimRho_apply, onesVec_apply p, mul_one, Pi.zero_apply]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_fimAt_apply g hg hg_bdd π ν i j,
    show (fun s ↦ ∑ j : Fin p, fimAt g π s i j) = fun _ ↦ (0 : ℝ) from funext fun s ↦ by
      simpa only [Matrix.mulVec, dotProduct, onesVec_apply p, mul_one, Pi.zero_apply] using
        congrFun (fimAt_mulVec_onesVec_eq_zero g hg hg_bdd π s (hg_sum s)) i, integral_zero]

/-- Under `∀ s a, ∑ i, g(s, a) i = 1`, `fimRho` acts identically on `v` and `perpOnes p v`. -/
theorem fimRho_mulVec_eq_perpOnes (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1) (π : Kernel S A) [IsMarkovKernel π]
    (v : EuclideanSpace ℝ (Fin p)) :
    fimRho P γ ρ g π *ᵥ v.ofLp = fimRho P γ ρ g π *ᵥ (perpOnes p v).ofLp := by
  rw [show (perpOnes p v).ofLp = v.ofLp - ((p : ℝ)⁻¹ * ⟪v, onesVec p⟫_ℝ) • (onesVec p).ofLp by
      rw [perpOnes_def, WithLp.ofLp_sub, WithLp.ofLp_smul],
    Matrix.mulVec_sub, Matrix.mulVec_smul,
    fimRho_mulVec_onesVec_eq_zero P hγ₀ hγ₁ ρ g hg hg_bdd hg_sum π, smul_zero, sub_zero]

/-- Integrated simplex quadratic coercivity of `fimRho` on `perpOnes p v`. -/
theorem fimRho_quadratic_perpOnes_ge_simplex [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (π : Kernel S A) [IsMarkovKernel π] (v : EuclideanSpace ℝ (Fin p)) :
    (∫ s, (isHermitian_featureCovAt g π s).minEigenvalue ∂(occupancyMeasure P γ ρ π)) *
        ‖perpOnes p v‖ ^ 2 ≤
      (perpOnes p v).ofLp ⬝ᵥ (fimRho P γ ρ g π *ᵥ (perpOnes p v).ofLp) := by
  let ν := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure ν := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  let w := perpOnes p v
  rw [fimRho_dotProduct_mulVec_eq P hγ₀ hγ₁ ρ g hg hg_bdd π w.ofLp w.ofLp, ← integral_mul_const]
  exact integral_mono ((integrable_minEigenvalue_featureCovAt g hg hg_bdd π ν).mul_const _)
    (integrable_dotProduct_fimAt_mulVec g hg hg_bdd π ν w.ofLp w.ofLp)
    fun s ↦ minEigenvalue_featureCovAt_mul_norm_sq_perpOnes_le g hg hg_bdd π s (hg_sum s) v

/-- Integrated simplex operator-norm coercivity of `fimRho` on `perpOnes p v`. -/
theorem norm_fimRho_mulVec_perpOnes_ge_simplex [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (π : Kernel S A) [IsMarkovKernel π] (v : EuclideanSpace ℝ (Fin p)) :
    (∫ s, (isHermitian_featureCovAt g π s).minEigenvalue ∂(occupancyMeasure P γ ρ π)) *
        ‖perpOnes p v‖ ≤
      ‖(WithLp.toLp 2 (fimRho P γ ρ g π *ᵥ (perpOnes p v).ofLp) : EuclideanSpace ℝ (Fin p))‖ :=
  mul_norm_le_norm_of_dotProduct_ge
    (fimRho_quadratic_perpOnes_ge_simplex P hγ₀ hγ₁ ρ g hg hg_bdd hg_sum π v)

/-- Integrated simplex operator-norm coercivity of `fimRho` (`L1175–1176`). -/
theorem norm_fimRho_mulVec_ge_simplex [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (π : Kernel S A) [IsMarkovKernel π] (v : EuclideanSpace ℝ (Fin p)) :
    (∫ s, (isHermitian_featureCovAt g π s).minEigenvalue ∂(occupancyMeasure P γ ρ π)) *
        ‖perpOnes p v‖ ≤
      ‖(WithLp.toLp 2 (fimRho P γ ρ g π *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin p))‖ := by
  rw [fimRho_mulVec_eq_perpOnes P hγ₀ hγ₁ ρ g hg hg_bdd hg_sum π v]
  exact norm_fimRho_mulVec_perpOnes_ge_simplex P hγ₀ hγ₁ ρ g hg hg_bdd hg_sum π v

end SimplexCoercivity

end SimplexSingularityAndInterlacing

end Papers.arxiv_2605_24939

end
