module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04574.GaussianRangeEst
public import Papers.arxiv_2610_04574.OneLevelRecovery

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Randomized One-Level Quasi-Optimal Recovery with Sketch Reuse

Proves the randomized one-level recovery guarantee with sketch reuse over `[RCLike 𝕜]` under
standard Lean axioms: orthogonal right-projection product laws for `stdGaussianFieldMatrix`,
expected squared far-field residual bounds after block nullification, second-moment bounds for
Moore–Penrose nearby-block extraction under sketch reuse, and expected squared and unsquared
Frobenius quasi-optimality against `BoxPartition.OneLevelClass`, both for an arbitrary compressed
subset `P.proc` and specialized to `P.proc = Finset.univ`.

## Main declarations
* `Papers.arxiv_2610_04574.measurePreserving_mul_right_prod_stdGaussianFieldMatrix`,
  `Papers.arxiv_2610_04574.measurePreserving_sumCols_stdGaussianFieldMatrix`
* `Papers.arxiv_2610_04574.BoxPartition`: `betaBox`, `maxBeta`,
  `integral_complLeftSingularCols_nullified_farRowBlock_sq_le`, `integrable_boxRowErrSq`,
  `integral_boxRowErrSq_le`, `integral_boxRowErrSq_le_of_mem_oneLevelClass`,
  `integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le`,
  `oneLevel_recovery_expected_frobenius_le`, `oneLevel_recovery_expected_frobenius_le_univ`

## Source correspondence
Corresponds to `main_flat.tex`.

## Formalization Notes
None.
-/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius
namespace Papers.arxiv_2610_04574

/-! ### 1. Gaussian Column-Splitting and Probability-Measure $L^2 \to L^1$ Helpers -/
section GaussianSplitHelpers
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Joint product law of two mutually orthogonal right isometric projections `(G * H₁, G * H₂)`
of a standard Gaussian matrix `G ~ stdGaussianFieldMatrix 𝕜 m n`. -/
theorem measurePreserving_mul_right_prod_stdGaussianFieldMatrix
    {m n l₁ l₂ : Type*} [Fintype m] [Fintype n] [Fintype l₁] [DecidableEq l₁]
    [Fintype l₂] [DecidableEq l₂] {H₁ : Matrix n l₁ 𝕜} {H₂ : Matrix n l₂ 𝕜}
    (hH₁ : H₁ᴴ * H₁ = 1) (hH₂ : H₂ᴴ * H₂ = 1) (horth : H₁ᴴ * H₂ = 0) :
    MeasurePreserving (fun G : Matrix m n 𝕜 ↦ (G * H₁, G * H₂)) (stdGaussianFieldMatrix 𝕜 m n)
      ((stdGaussianFieldMatrix 𝕜 m l₁).prod (stdGaussianFieldMatrix 𝕜 m l₂)) := by
  have hmp₁ := measurePreserving_mul_right_stdGaussianFieldMatrix (m := m) hH₁
  have hmp₂ := measurePreserving_mul_right_stdGaussianFieldMatrix (m := m) hH₂
  refine ⟨hmp₁.measurable.prodMk hmp₂.measurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hmp₁.measurable.aemeasurable
    hmp₂.measurable.aemeasurable).mp
      (indepFun_mul_right_stdGaussianFieldMatrix_of_conjTranspose_mul_eq_zero (m := m) horth),
    hmp₁.map_eq, hmp₂.map_eq]
/-- Restricting columns of `G ~ stdGaussianFieldMatrix 𝕜 m (n₁ ⊕ n₂)` to `Sum.inl` and `Sum.inr`
pushes `stdGaussianFieldMatrix` to the product Gaussian law. -/
theorem measurePreserving_sumCols_stdGaussianFieldMatrix
    (m n₁ n₂ : Type*) [Fintype m] [Fintype n₁] [Fintype n₂] :
    MeasurePreserving (fun G : Matrix m (n₁ ⊕ n₂) 𝕜 ↦ (G.submatrix id Sum.inl,
      G.submatrix id Sum.inr)) (stdGaussianFieldMatrix 𝕜 m (n₁ ⊕ n₂))
      ((stdGaussianFieldMatrix 𝕜 m n₁).prod (stdGaussianFieldMatrix 𝕜 m n₂)) := by
  classical
  let H₁ : Matrix (n₁ ⊕ n₂) n₁ 𝕜 := (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) 𝕜).submatrix id Sum.inl
  let H₂ : Matrix (n₁ ⊕ n₂) n₂ 𝕜 := (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) 𝕜).submatrix id Sum.inr
  have hH₁ : H₁ᴴ * H₁ = 1 := by ext; simp [H₁, Matrix.mul_apply, Matrix.one_apply]
  have hH₂ : H₂ᴴ * H₂ = 1 := by ext; simp [H₂, Matrix.mul_apply, Matrix.one_apply]
  have horth : H₁ᴴ * H₂ = 0 := by ext; simp [H₁, H₂, Matrix.mul_apply, Matrix.one_apply]
  exact (measurePreserving_mul_right_prod_stdGaussianFieldMatrix (m := m) hH₁ hH₂ horth).congr
    ((Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply))
    (ae_of_all _ fun _ ↦ Prod.ext
      (Matrix.ext fun _ _ ↦ by simp [H₁, Matrix.mul_apply, Matrix.one_apply])
      (Matrix.ext fun _ _ ↦ by simp [H₂, Matrix.mul_apply, Matrix.one_apply]))
private lemma frobenius_norm_submatrix_row_equiv {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] (M : Matrix m₂ n 𝕜) (e : m₁ ≃ m₂) : ‖M.submatrix e id‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum, ← e.sum_comp]; rfl
private lemma m_mul_loc {X m l n : Type*} [MeasurableSpace X] [Fintype l]
    {f : X → Matrix m l 𝕜} {g : X → Matrix l n 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := TauCeti.measurable_matrix_mul.comp (hf.prodMk hg)
private lemma m_conj_loc {X m n : Type*} [MeasurableSpace X] {f : X → Matrix m n 𝕜}
    (hf : Measurable f) : Measurable fun x ↦ (f x)ᴴ :=
  Measurable.of_eval_matrix _ fun i j ↦
    RCLike.continuous_conj.measurable.comp ((Matrix.measurable_apply (i := j) (j := i)).comp hf)
private lemma m_frob_sq_loc {X m n : Type*} [MeasurableSpace X] [Fintype m] [Fintype n]
    {f : X → Matrix m n 𝕜} (hf : Measurable f) : Measurable fun x ↦ ‖f x‖ ^ 2 := by
  rw [funext fun x ↦ frobenius_norm_sq_eq_sum (f x)]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).norm.pow_const 2
private lemma integrable_and_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} {c : ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hc_nn : 0 ≤ c) (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal c) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ c := by
  have hlt : HasFiniteIntegral f ν := by
    change ∫⁻ x, ‖f x‖ₑ ∂ν < ⊤
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable f ν := ⟨hf_meas.aestronglyMeasurable, hlt⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hc_nn).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)).trans_le hlint)⟩
private lemma integrable_and_integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf2 : Integrable (fun x ↦ f x ^ 2) ν) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) := by
  have hf_int : Integrable f ν :=
    ((integrable_const (1 : ℝ)).add hf2).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf_nn x)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (f x - 1)])
  refine ⟨hf_int, ?_⟩; set m : ℝ := ∫ x, f x ∂ν; have hm_nn : 0 ≤ m := integral_nonneg hf_nn
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) ν :=
    hf2.sub (hf_int.const_mul (2 * m))
  have hvar_nn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 from funext fun _ ↦
      by ring, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf2 (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar_nn
  rw [← Real.sqrt_sq hm_nn]; refine Real.sqrt_le_sqrt ?_
  change 0 ≤ (∫ x, f x ^ 2 ∂ν) - 2 * m * m + m ^ 2 at hvar_nn; nlinarith
end GaussianSplitHelpers

namespace BoxPartition
/-! ### 2. Boxwise and Maximum Local Recovery Factors -/
section RecoveryFactors
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  (P : BoxPartition B Dom)
/-- Local one-level randomized recovery factor for box `τ` at oversampling parameter `p`. -/
def betaBox (p : ℕ) (τ : B) : ℝ := oneLevelBetaFactor (P.k τ) p (P.nearDim τ)
theorem betaBox_def (p : ℕ) (τ : B) :
    P.betaBox p τ = oneLevelBetaFactor (P.k τ) p (P.nearDim τ) := by rfl
theorem betaBox_nonneg (p : ℕ) (τ : B) : 0 ≤ P.betaBox p τ := by
  rw [betaBox_def, oneLevelBetaFactor_def]
  exact mul_nonneg (gaussianRangeAlpha_nonneg (P.k τ) p) (Real.sqrt_nonneg _)
theorem one_le_betaBox {p : ℕ} (τ : B) (hp : 2 ≤ p) : 1 ≤ P.betaBox p τ := by
  rw [betaBox_def]; exact one_le_oneLevelBetaFactor (P.nearDim τ) hp
theorem betaBox_pos {p : ℕ} (τ : B) (hp : 2 ≤ p) : 0 < P.betaBox p τ := by
  rw [betaBox_def]; exact oneLevelBetaFactor_pos (P.nearDim τ) hp
theorem betaBox_sq {p : ℕ} (τ : B) (hp : 2 ≤ p) : (P.betaBox p τ) ^ 2 =
    gaussianRangeAlphaSq (P.k τ) p * (1 + (P.nearDim τ : ℝ) / ((P.k τ : ℝ) + p - 1)) := by
  rw [betaBox_def]; exact oneLevelBetaFactor_sq (P.nearDim τ) hp
/-- Maximum local one-level recovery factor across compressed boxes `τ ∈ P.proc`. -/
def maxBeta (p : ℕ) : ℝ := P.proc.fold max 0 (P.betaBox p)
theorem maxBeta_def (p : ℕ) : P.maxBeta p = P.proc.fold max 0 (P.betaBox p) := by rfl
theorem maxBeta_nonneg (p : ℕ) : 0 ≤ P.maxBeta p :=
  (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
theorem maxBeta_le_iff {p : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    P.maxBeta p ≤ c ↔ ∀ τ ∈ P.proc, P.betaBox p τ ≤ c := by
  rw [maxBeta_def, Finset.fold_max_le]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
theorem betaBox_le_maxBeta (p : ℕ) {τ : B} (hτ : τ ∈ P.proc) : P.betaBox p τ ≤ P.maxBeta p :=
  (P.maxBeta_le_iff (P.maxBeta_nonneg p)).mp le_rfl τ hτ
theorem betaBox_sq_le_maxBeta_sq (p : ℕ) {τ : B} (hτ : τ ∈ P.proc) :
    (P.betaBox p τ) ^ 2 ≤ (P.maxBeta p) ^ 2 :=
  pow_le_pow_left₀ (P.betaBox_nonneg p τ) (P.betaBox_le_maxBeta p hτ) 2
theorem maxBeta_eq_sup' (p : ℕ) (hne : P.proc.Nonempty) :
    P.maxBeta p = P.proc.sup' hne (P.betaBox p) :=
  le_antisymm ((P.maxBeta_le_iff ((P.betaBox_nonneg p hne.choose).trans
    (Finset.le_sup' (P.betaBox p) hne.choose_spec))).mpr fun _ hτ ↦ Finset.le_sup' (P.betaBox p) hτ)
    (Finset.sup'_le hne _ fun _ hτ ↦ P.betaBox_le_maxBeta p hτ)
theorem maxBeta_eq_univ_sup' [Nonempty B] (p : ℕ) (hproc : P.proc = Finset.univ) :
    P.maxBeta p = Finset.univ.sup' Finset.univ_nonempty (P.betaBox p) := by
  rw [P.maxBeta_eq_sup' p (hproc ▸ Finset.univ_nonempty)]; congr
theorem minSampleWidth_eq_univ_sup' [Nonempty B] (p : ℕ) (hproc : P.proc = Finset.univ) :
    P.minSampleWidth p = Finset.univ.sup' Finset.univ_nonempty fun τ ↦ P.nearDim τ + P.k τ + p := by
  rw [P.minSampleWidth_eq_sup' p (hproc ▸ Finset.univ_nonempty)]; congr
/-- Splitting a global Gaussian test matrix into near-field and far-field row blocks for box `τ`
pushes `stdGaussianFieldMatrix` to the product Gaussian law. -/
theorem measurePreserving_nearFarTestBlock {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜] (τ : B) :
    MeasurePreserving (fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ (P.nearTestBlock Ω τ, P.farTestBlock Ω τ))
      (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ((stdGaussianFieldMatrix 𝕜 (P.NearIdx τ) κ).prod
        (stdGaussianFieldMatrix 𝕜 (P.FarIdx τ) κ)) := by
  refine ((measurePreserving_sumRows_stdGaussianFieldMatrix (𝕜 := 𝕜) (P.NearIdx τ) (P.FarIdx τ)
      κ).comp (measurePreserving_submatrix_equiv_stdGaussianFieldMatrix (𝕜 := 𝕜)
      (P.nearFarEquiv τ) (Equiv.refl κ))).congr ?_
    (ae_of_all _ fun _ ↦ Prod.ext (Matrix.ext fun _ _ ↦ by simp) (Matrix.ext fun _ _ ↦ by simp))
  exact (Measurable.of_eval_matrix _ fun x j ↦ by
      simpa only [nearTestBlock_apply] using
        Matrix.measurable_apply (i := (⟨x.1.1, x.2⟩ : P.TotalIdx)) (j := j)).prodMk
    (Measurable.of_eval_matrix _ fun y j ↦ by
      simpa only [farTestBlock_apply] using
        Matrix.measurable_apply (i := (⟨y.1.1, y.2⟩ : P.TotalIdx)) (j := j))
/-- Restricting a global Gaussian test matrix to `P.NearIdx τ` preserves the standard Gaussian
matrix law. -/
theorem measurePreserving_nearTestBlock {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜] (τ : B) :
    MeasurePreserving (fun Ω : Matrix P.TotalIdx κ 𝕜 ↦ P.nearTestBlock Ω τ)
      (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) (stdGaussianFieldMatrix 𝕜 (P.NearIdx τ) κ) :=
  (measurePreserving_fst (μ := stdGaussianFieldMatrix 𝕜 (P.NearIdx τ) κ)
    (ν := stdGaussianFieldMatrix 𝕜 (P.FarIdx τ) κ)).comp (P.measurePreserving_nearFarTestBlock τ)
/-- When `P.nearDim τ ≤ Fintype.card κ` on every `τ ∈ P.proc`, a global Gaussian test matrix almost
surely has positive-definite near-field Gram matrices on all `τ ∈ P.proc`. -/
theorem ae_posDef_nearTestBlock {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜]
    (hcard : ∀ τ ∈ P.proc, P.nearDim τ ≤ Fintype.card κ) :
    ∀ᵐ Ω ∂stdGaussianFieldMatrix 𝕜 P.TotalIdx κ,
      ∀ τ ∈ P.proc, (P.nearTestBlock Ω τ * (P.nearTestBlock Ω τ)ᴴ).PosDef := by
  rw [eventually_all_finset P.proc]; intro τ hτ
  exact (P.measurePreserving_nearTestBlock τ).quasiMeasurePreserving.ae
    (ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix (𝕜 := 𝕜)
      (by rw [P.card_nearIdx τ]; exact hcard τ hτ))
end RecoveryFactors

/-! ### 3. Far-Field Residual and Boxwise Row-Error Second-Moment Bounds -/
section BoxRowMomentBounds
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  [∀ τ, DecidableEq (Dom τ)] (P : BoxPartition B Dom)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
private lemma measurable_complResProd (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (r : ℕ) :
    Measurable fun Ω₁ : Matrix (P.FarIdx τ.1) (Fin r) 𝕜 ↦
      (complLeftSingularCols (P.farRowBlock A τ.1 * Ω₁) (P.k τ.1) (P.k_le τ.1 τ.2))ᴴ *
        P.farRowBlock A τ.1 :=
  m_mul_loc (m_conj_loc ((measurable_complLeftSingularCols (P.k τ.1) (P.k_le τ.1 τ.2)).comp
    (m_mul_loc measurable_const measurable_id))) measurable_const
private lemma recoveredRes_farRowBlock_submatrix {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (Ω : Matrix P.TotalIdx κ 𝕜) (τ : P.proc) (hs : P.nearDim τ.1 + (P.k τ.1 + p) ≤ Fintype.card κ) :
    (P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1 =
      ((complLeftSingularCols (P.farRowBlock A τ.1 * (P.farTestBlock Ω τ.1 *
        orthonormalNullCols (P.nearTestBlock Ω τ.1) (P.k τ.1 + p)))
        (P.k τ.1) (P.k_le τ.1 τ.2))ᴴ * P.farRowBlock A τ.1).submatrix
        (Fin.castOrderIso (P.resDim_apply τ.1)).toEquiv id := by
  rw [P.recoveredResBasis_def]; simp only [τ.2, ↓reduceDIte]
  rw [P.nullifiedSketch_eq_farRowBlock_mul A Ω hs, P.nullCols_def]; ext; simp [Matrix.mul_apply]
private lemma lintegral_complRes_nullified_le {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : P.proc) (G : Matrix (P.NearIdx τ.1) κ 𝕜) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    ∫⁻ Ω_F, ENNReal.ofReal (‖(complLeftSingularCols
      (P.farRowBlock A τ.1 * (Ω_F * orthonormalNullCols G (P.k τ.1 + p)))
      (P.k τ.1) (P.k_le τ.1 τ.2))ᴴ * P.farRowBlock A τ.1‖ ^ 2)
      ∂stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) κ ≤
      ENNReal.ofReal (gaussianRangeAlphaSq (P.k τ.1) p * ‖P.farRowBlock A τ.1 - M‖ ^ 2) := by
  have hs_card : Fintype.card (P.NearIdx τ.1) + (P.k τ.1 + p) ≤ Fintype.card κ := by
    rw [P.card_nearIdx τ.1]; omega
  have hmp := measurePreserving_mul_right_stdGaussianFieldMatrix (m := P.FarIdx τ.1)
    (isOrthonormalCols_iff.mp (isOrthonormalCols_orthonormalNullCols (G := G) hs_card))
  have hψ_m := m_frob_sq_loc (P.measurable_complResProd A τ (P.k τ.1 + p))
  have hint₁ :=
    integrable_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_stdGaussianFieldMatrix
      (P.farRowBlock A τ.1) (P.k_pos τ.1 τ.2) (P.k_le τ.1 τ.2) hp (Fintype.card_fin _)
  rw [← lintegral_map hψ_m.ennreal_ofReal hmp.measurable, hmp.map_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (integral_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_le
      (P.farRowBlock A τ.1) (P.k_pos τ.1 τ.2) (P.k_le τ.1 τ.2) hp (Fintype.card_fin _) hM)
/-- Conditional expectation bound for the discarded far-field residual block given any fixed
near-field test block `G`. -/
theorem integral_complLeftSingularCols_nullified_farRowBlock_sq_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (G : Matrix (P.NearIdx τ.1) κ 𝕜)
    (hp : 2 ≤ p) (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    ∫ Ω_F, ‖(complLeftSingularCols
      (P.farRowBlock A τ.1 * (Ω_F * orthonormalNullCols G (P.k τ.1 + p)))
      (P.k τ.1) (P.k_le τ.1 τ.2))ᴴ * P.farRowBlock A τ.1‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) κ) ≤
      gaussianRangeAlphaSq (P.k τ.1) p * ‖P.farRowBlock A τ.1 - M‖ ^ 2 :=
  (integrable_and_integral_le_of_lintegral_le
    ((m_frob_sq_loc (P.measurable_complResProd A τ (P.k τ.1 + p))).comp
      (m_mul_loc measurable_id measurable_const)) (fun _ ↦ sq_nonneg _)
    (mul_nonneg (gaussianRangeAlphaSq_pos _ _).le (sq_nonneg _))
    (P.lintegral_complRes_nullified_le A τ G hp hs hM)).2
private lemma integrable_and_integral_boxRowErrSq_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    Integrable (fun Ω ↦ P.boxRowErrSq p A Ω τ) (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ∧
      ∫ Ω, P.boxRowErrSq p A Ω τ ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
        (P.betaBox p τ.1) ^ 2 * ‖P.farRowBlock A τ.1 - M‖ ^ 2 := by
  let A_F := P.farRowBlock A τ.1; let hk1 := P.k_pos τ.1 τ.2; let hk_le := P.k_le τ.1 τ.2
  have hs_assoc : P.nearDim τ.1 + (P.k τ.1 + p) ≤ Fintype.card κ := by omega
  have hs_card : Fintype.card (P.NearIdx τ.1) + (P.k τ.1 + p) ≤ Fintype.card κ := by
    rwa [P.card_nearIdx τ.1]
  let μ_G := stdGaussianFieldMatrix 𝕜 (P.NearIdx τ.1) κ
  let μ_F := stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) κ
  let μ_F1 := stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) (Fin (P.k τ.1 + p))
  let μ_F2 := stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) (Fin (Fintype.card (P.NearIdx τ.1)))
  let CF_pair : Matrix (P.NearIdx τ.1) κ 𝕜 × Matrix (P.FarIdx τ.1) κ 𝕜 → _ := fun q ↦
    (complLeftSingularCols (A_F * (q.2 * orthonormalNullCols q.1 (P.k τ.1 + p))) (P.k τ.1) hk_le)ᴴ *
      A_F
  have hCFp_m : Measurable CF_pair := (P.measurable_complResProd A τ (P.k τ.1 + p)).comp
    (m_mul_loc measurable_snd ((measurable_orthonormalNullCols (P.k τ.1 + p)).comp measurable_fst))
  let φ : Matrix (P.NearIdx τ.1) κ 𝕜 × Matrix (P.FarIdx τ.1) κ 𝕜 → ℝ := fun q ↦
    ‖CF_pair q‖ ^ 2 + ‖CF_pair q * (q.2 * orthonormalRangeCols q.1) *
      ((orthonormalRangeCols q.1)ᴴ * q.1.pinv)‖ ^ 2
  have hH₂_m := measurable_orthonormalRangeCols.comp
    (measurable_fst : Measurable (Prod.fst : Matrix (P.NearIdx τ.1) κ 𝕜 ×
      Matrix (P.FarIdx τ.1) κ 𝕜 → _))
  have hφ_m : Measurable φ := (m_frob_sq_loc hCFp_m).add (m_frob_sq_loc (m_mul_loc
    (m_mul_loc hCFp_m (m_mul_loc measurable_snd hH₂_m))
    (m_mul_loc (m_conj_loc hH₂_m) (measurable_matrix_pinv.comp measurable_fst))))
  have hbox_eq_φ (Ω : Matrix P.TotalIdx κ 𝕜) :
      P.boxRowErrSq p A Ω τ = φ (P.nearTestBlock Ω τ.1, P.farTestBlock Ω τ.1) := by
    rw [P.boxRowErrSq_def]; dsimp only
    rw [P.recoveredRes_farRowBlock_submatrix A Ω τ hs_assoc, frobenius_norm_submatrix_row_equiv]
    congr 2; set e_res := (Fin.castOrderIso (P.resDim_apply τ.1)).toEquiv
    set M₀ := CF_pair (P.nearTestBlock Ω τ.1, P.farTestBlock Ω τ.1)
    set H₂ := orthonormalRangeCols (P.nearTestBlock Ω τ.1)
    rw [show M₀.submatrix e_res id * (P.farTestBlock Ω τ.1 * H₂) *
        (H₂ᴴ * (P.nearTestBlock Ω τ.1).pinv) =
      (M₀ * (P.farTestBlock Ω τ.1 * H₂) * (H₂ᴴ * (P.nearTestBlock Ω τ.1).pinv)).submatrix e_res id
      by ext; simp [Matrix.mul_apply], frobenius_norm_submatrix_row_equiv]
  have hslice : ∀ G : Matrix (P.NearIdx τ.1) κ 𝕜, (G * Gᴴ).PosDef →
      ∫⁻ Ω_F, ENNReal.ofReal (φ (G, Ω_F)) ∂μ_F ≤
        ENNReal.ofReal (gaussianRangeAlphaSq (P.k τ.1) p * ‖A_F - M‖ ^ 2 * (1 + ‖G.pinv‖ ^ 2)) := by
    intro G hG; let H₂ := orthonormalRangeCols G
    have hmp_π := measurePreserving_mul_right_prod_stdGaussianFieldMatrix (m := P.FarIdx τ.1)
      (isOrthonormalCols_iff.mp (isOrthonormalCols_orthonormalNullCols (G := G) hs_card))
      (isOrthonormalCols_iff.mp (isOrthonormalCols_orthonormalRangeCols hG))
      (orthonormalNullCols_conjTranspose_mul_orthonormalRangeCols hs_card)
    let CF_fn := fun Ω₁ : Matrix (P.FarIdx τ.1) (Fin (P.k τ.1 + p)) 𝕜 ↦
      (complLeftSingularCols (A_F * Ω₁) (P.k τ.1) hk_le)ᴴ * A_F
    have hCF_m := (P.measurable_complResProd A τ (P.k τ.1 + p)).comp
      (measurable_fst : Measurable (Prod.fst : Matrix (P.FarIdx τ.1) (Fin (P.k τ.1 + p)) 𝕜 ×
        Matrix (P.FarIdx τ.1) (Fin (Fintype.card (P.NearIdx τ.1))) 𝕜 → _))
    let ψ : _ × Matrix (P.FarIdx τ.1) (Fin (Fintype.card (P.NearIdx τ.1))) 𝕜 → ℝ :=
      fun w ↦ ‖CF_fn w.1‖ ^ 2 + ‖CF_fn w.1 * w.2 * (H₂ᴴ * G.pinv)‖ ^ 2
    have hψ_m : Measurable ψ := (m_frob_sq_loc hCF_m).add
      (m_frob_sq_loc (m_mul_loc (m_mul_loc hCF_m measurable_snd) measurable_const))
    rw [show ∫⁻ Ω_F, ENNReal.ofReal (φ (G, Ω_F)) ∂μ_F =
          ∫⁻ w, ENNReal.ofReal (ψ w) ∂(μ_F1.prod μ_F2) by
        rw [← hmp_π.map_eq, lintegral_map hψ_m.ennreal_ofReal hmp_π.measurable],
      lintegral_prod _ hψ_m.ennreal_ofReal.aemeasurable]
    have hinner (Ω₁) : ∫⁻ Ω₂, ENNReal.ofReal (ψ (Ω₁, Ω₂)) ∂μ_F2 =
        ENNReal.ofReal (‖CF_fn Ω₁‖ ^ 2 * (1 + ‖G.pinv‖ ^ 2)) := by
      have hint₂ : Integrable (fun Ω₂ ↦ ψ (Ω₁, Ω₂)) μ_F2 := (integrable_const (‖CF_fn Ω₁‖ ^ 2)).add
        (integrable_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq (CF_fn Ω₁) (H₂ᴴ * G.pinv))
      rw [← ofReal_integral_eq_lintegral_ofReal hint₂
        (ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
      congr 1; dsimp only [ψ]
      rw [integral_add (integrable_const _)
          (integrable_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq _ _),
        integral_const, probReal_univ, one_smul,
        integral_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq,
        frobenius_norm_orthonormalRangeCols_conjTranspose_mul_pinv hG]; ring
    simp_rw [hinner]
    have hint₁ :=
      integrable_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_stdGaussianFieldMatrix
        A_F hk1 hk_le hp (Fintype.card_fin _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint₁.mul_const _)
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity)), integral_mul_const]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (integral_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_le
        A_F hk1 hk_le hp (Fintype.card_fin _) hM) (by positivity))
  let q : ℕ := Fintype.card κ - P.nearDim τ.1
  have hcard_q : Fintype.card κ = Fintype.card (P.NearIdx τ.1) + q := by
    rw [P.card_nearIdx τ.1]; omega
  have hq2 : 2 ≤ q := by omega
  have hpinv_int := integrable_frobenius_norm_pinv_sq_stdGaussianFieldMatrix (𝕜 := 𝕜) hcard_q hq2
  have hpinv_le : ∫ G, ‖G.pinv‖ ^ 2 ∂μ_G ≤ (P.nearDim τ.1 : ℝ) / ((P.k τ.1 : ℝ) + p - 1) := by
    refine (integral_frobenius_norm_pinv_sq_stdGaussianFieldMatrix_le (𝕜 := 𝕜) hcard_q hq2).trans ?_
    rw [P.card_nearIdx τ.1]; have hkR : (1 : ℝ) ≤ P.k τ.1 := by exact_mod_cast hk1
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hkp_q : (P.k τ.1 : ℝ) + p ≤ q := by exact_mod_cast (show P.k τ.1 + p ≤ q by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
  let C_α : ℝ := gaussianRangeAlphaSq (P.k τ.1) p * ‖A_F - M‖ ^ 2
  have hC_nn : 0 ≤ C_α := mul_nonneg (gaussianRangeAlphaSq_pos _ _).le (sq_nonneg _)
  have hG_rhs_int : Integrable (fun G ↦ C_α * (1 + ‖G.pinv‖ ^ 2)) μ_G :=
    ((integrable_const (1 : ℝ)).add hpinv_int).const_mul C_α
  have hmp_nf := P.measurePreserving_nearFarTestBlock (𝕜 := 𝕜) (κ := κ) τ.1
  refine integrable_and_integral_le_of_lintegral_le (P.measurable_boxRowErrSq p A τ)
    (fun Ω ↦ by rw [P.boxRowErrSq_def]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by positivity) ?_
  rw [show ∫⁻ Ω, ENNReal.ofReal (P.boxRowErrSq p A Ω τ) ∂stdGaussianFieldMatrix 𝕜 P.TotalIdx κ =
        ∫⁻ x, ENNReal.ofReal (φ x) ∂(μ_G.prod μ_F) by
      rw [← hmp_nf.map_eq, lintegral_map hφ_m.ennreal_ofReal hmp_nf.measurable]
      exact lintegral_congr fun Ω ↦ congrArg ENNReal.ofReal (hbox_eq_φ Ω),
    lintegral_prod _ hφ_m.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono_ae ((ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix (𝕜 := 𝕜)
    (by omega)).mono hslice)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hG_rhs_int
    (ae_of_all _ fun _ ↦ mul_nonneg hC_nn (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add (integrable_const _) hpinv_int, integral_const,
    probReal_univ, one_smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpinv_le) hC_nn).trans_eq
    (by dsimp only [C_α]; rw [P.betaBox_sq τ.1 hp]; ring)
/-- Integrability of `P.boxRowErrSq p A · τ` under `stdGaussianFieldMatrix 𝕜 P.TotalIdx κ`. -/
theorem integrable_boxRowErrSq {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc)
    (hp : 2 ≤ p) (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    Integrable (fun Ω ↦ P.boxRowErrSq p A Ω τ) (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) :=
  (P.integrable_and_integral_boxRowErrSq_le A τ hp hs (M := 0) (by simp)).1
/-- Second-moment bound for `P.boxRowErrSq p A · τ` against any rank-`≤ P.k τ.1` matrix `M`. -/
theorem integral_boxRowErrSq_le {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc)
    (hp : 2 ≤ p) (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    ∫ Ω, P.boxRowErrSq p A Ω τ ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      (P.betaBox p τ.1) ^ 2 * ‖P.farRowBlock A τ.1 - M‖ ^ 2 :=
  (P.integrable_and_integral_boxRowErrSq_le A τ hp hs hM).2
/-- Second-moment bound for `P.boxRowErrSq p A · τ` against any `Ā ∈ P.OneLevelClass 𝕜`. -/
theorem integral_boxRowErrSq_le_of_mem_oneLevelClass {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    ∫ Ω, P.boxRowErrSq p A Ω τ ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      (P.betaBox p τ.1) ^ 2 * ‖P.farRowBlock A τ.1 - P.farRowBlock Ā τ.1‖ ^ 2 :=
  P.integral_boxRowErrSq_le A τ hp hs (P.rank_farRowBlock_le_of_mem_oneLevelClass hĀ τ.2)
/-- Second-moment bound for `P.boxRowErrSq p A · τ` in terms of `bestRankApproxErrSq`. -/
theorem integral_boxRowErrSq_le_bestRankApproxErrSq {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    ∫ Ω, P.boxRowErrSq p A Ω τ ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      (P.betaBox p τ.1) ^ 2 * bestRankApproxErrSq (P.farRowBlock A τ.1) (P.k τ.1) := by
  have hβ_pos : 0 < (P.betaBox p τ.1) ^ 2 := sq_pos_of_pos (P.betaBox_pos τ.1 hp)
  rw [← div_le_iff₀' hβ_pos, le_bestRankApproxErrSq_iff]; intro M hM; rw [div_le_iff₀' hβ_pos]
  exact P.integral_boxRowErrSq_le A τ hp hs hM
/-- Adjoint column-block second-moment bound for `P.boxRowErrSq p Aᴴ · σ` against any competitor
`Ā ∈ P.OneLevelClass 𝕜`. -/
theorem integral_boxRowErrSq_conjTranspose_le_of_mem_oneLevelClass {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (σ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim σ.1 + P.k σ.1 + p ≤ Fintype.card κ) :
    ∫ Ψ, P.boxRowErrSq p Aᴴ Ψ σ ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      (P.betaBox p σ.1) ^ 2 * ‖P.farColBlock A σ.1 - P.farColBlock Ā σ.1‖ ^ 2 := by
  rw [show ‖P.farColBlock A σ.1 - P.farColBlock Ā σ.1‖ =
      ‖P.farRowBlock Aᴴ σ.1 - P.farRowBlock Āᴴ σ.1‖ by
    rw [← P.conjTranspose_farColBlock A σ.1, ← P.conjTranspose_farColBlock Ā σ.1,
      ← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]]
  exact P.integral_boxRowErrSq_le_of_mem_oneLevelClass Aᴴ
    (P.conjTranspose_mem_oneLevelClass hĀ) σ hp hs
private lemma integrable_and_integral_recoveredResBasis_farRowBlock_sq_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    Integrable (fun Ω ↦ ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2)
        (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ∧
      ∫ Ω, ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2
        ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
        gaussianRangeAlphaSq (P.k τ.1) p * ‖P.farRowBlock A τ.1 - M‖ ^ 2 := by
  have hs_assoc : P.nearDim τ.1 + (P.k τ.1 + p) ≤ Fintype.card κ := by omega
  let φ : Matrix (P.NearIdx τ.1) κ 𝕜 × Matrix (P.FarIdx τ.1) κ 𝕜 → ℝ := fun q ↦
    ‖(complLeftSingularCols (P.farRowBlock A τ.1 * (q.2 * orthonormalNullCols q.1 (P.k τ.1 + p)))
      (P.k τ.1) (P.k_le τ.1 τ.2))ᴴ * P.farRowBlock A τ.1‖ ^ 2
  have hpw (Ω : Matrix P.TotalIdx κ 𝕜) :
      ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2 =
        φ (P.nearTestBlock Ω τ.1, P.farTestBlock Ω τ.1) := by
    rw [P.recoveredRes_farRowBlock_submatrix A Ω τ hs_assoc, frobenius_norm_submatrix_row_equiv]
  have hφ_m : Measurable φ := m_frob_sq_loc ((P.measurable_complResProd A τ (P.k τ.1 + p)).comp
    (m_mul_loc measurable_snd ((measurable_orthonormalNullCols (P.k τ.1 + p)).comp measurable_fst)))
  have hmp_nf := P.measurePreserving_nearFarTestBlock (𝕜 := 𝕜) (κ := κ) τ.1
  have hf_m : Measurable fun Ω : Matrix P.TotalIdx κ 𝕜 ↦
      ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2 := by
    rw [funext hpw]; exact hφ_m.comp hmp_nf.measurable
  refine integrable_and_integral_le_of_lintegral_le hf_m (fun _ ↦ sq_nonneg _)
    (mul_nonneg (gaussianRangeAlphaSq_pos _ _).le (sq_nonneg _)) ?_
  rw [show ∫⁻ Ω, ENNReal.ofReal
        (‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2)
        ∂stdGaussianFieldMatrix 𝕜 P.TotalIdx κ =
      ∫⁻ q, ENNReal.ofReal (φ q) ∂((stdGaussianFieldMatrix 𝕜 (P.NearIdx τ.1) κ).prod
        (stdGaussianFieldMatrix 𝕜 (P.FarIdx τ.1) κ)) by
      rw [← hmp_nf.map_eq, lintegral_map hφ_m.ennreal_ofReal hmp_nf.measurable]
      exact lintegral_congr fun Ω ↦ congrArg ENNReal.ofReal (hpw Ω),
    lintegral_prod _ hφ_m.ennreal_ofReal.aemeasurable]
  exact (lintegral_mono fun G ↦ P.lintegral_complRes_nullified_le A τ G hp hs hM).trans (by simp)
/-- Integrability of the squared Frobenius norm of the discarded far-field residual block. -/
theorem integrable_recoveredResBasis_conjTranspose_mul_farRowBlock_sq {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    Integrable (fun Ω ↦ ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2)
      (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) :=
  (P.integrable_and_integral_recoveredResBasis_farRowBlock_sq_le A τ hp hs (M := 0) (by simp)).1
/-- Marginalized expectation bound for the discarded far-field residual block against any
rank-`≤ P.k τ.1` matrix `M`. -/
theorem integral_recoveredResBasis_conjTranspose_mul_farRowBlock_sq_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ)
    {M : Matrix (Dom τ.1) (P.FarIdx τ.1) 𝕜} (hM : M.rank ≤ P.k τ.1) :
    ∫ Ω, ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      gaussianRangeAlphaSq (P.k τ.1) p * ‖P.farRowBlock A τ.1 - M‖ ^ 2 :=
  (P.integrable_and_integral_recoveredResBasis_farRowBlock_sq_le A τ hp hs hM).2
/-- Marginalized expectation bound for the discarded far-field residual block against any
admissible competitor `Ā ∈ P.OneLevelClass 𝕜`. -/
theorem integral_recoveredResBasis_conjTranspose_mul_farRowBlock_sq_le_of_mem_oneLevelClass
    {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    ∫ Ω, ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      gaussianRangeAlphaSq (P.k τ.1) p * ‖P.farRowBlock A τ.1 - P.farRowBlock Ā τ.1‖ ^ 2 :=
  P.integral_recoveredResBasis_conjTranspose_mul_farRowBlock_sq_le A τ hp hs
    (P.rank_farRowBlock_le_of_mem_oneLevelClass hĀ τ.2)
/-- Marginalized expectation bound for the discarded far-field residual block in terms of
`bestRankApproxErrSq`. -/
theorem integral_recoveredResBasis_conjTranspose_mul_farRowBlock_sq_le_bestRankApproxErrSq
    {p : ℕ} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : P.proc) (hp : 2 ≤ p)
    (hs : P.nearDim τ.1 + P.k τ.1 + p ≤ Fintype.card κ) :
    ∫ Ω, ‖(P.recoveredResBasis p (A * Ω) Ω τ.1)ᴴ * P.farRowBlock A τ.1‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 P.TotalIdx κ) ≤
      gaussianRangeAlphaSq (P.k τ.1) p * bestRankApproxErrSq (P.farRowBlock A τ.1) (P.k τ.1) := by
  have hα_pos := gaussianRangeAlphaSq_pos (P.k τ.1) p
  rw [← div_le_iff₀' hα_pos, le_bestRankApproxErrSq_iff]; intro M hM; rw [div_le_iff₀' hα_pos]
  exact P.integral_recoveredResBasis_conjTranspose_mul_farRowBlock_sq_le A τ hp hs hM
end BoxRowMomentBounds

/-! ### 4. Squared and Expected Frobenius One-Level Quasi-Optimality -/
section OneLevelQuasiOptimality
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  [∀ τ, DecidableEq (Dom τ)] (P : BoxPartition B Dom)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
private lemma measurable_norm_sub_singleLevelCompletedApprox (p : ℕ)
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Measurable (fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
        ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖) ∧
      Measurable (fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
        ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2) := by
  have hsub : Measurable fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
      A - P.singleLevelCompletedApprox p A ω.1 ω.2 :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_const.sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp
        (P.measurable_singleLevelCompletedApprox p A))
  have hsq := m_frob_sq_loc hsub; refine ⟨?_, hsq⟩
  rw [show (fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
      ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖) =
      fun ω ↦ Real.sqrt (‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2) from
    funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.continuous_sqrt.measurable.comp hsq
private lemma integrable_and_integral_sq_sub_singleLevelCompletedApprox_le_of_mem {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    let sketchLaw :=
      (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)
    Integrable (fun ω ↦ ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2) sketchLaw ∧
      ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2 ∂sketchLaw ≤
        2 * (P.maxBeta p) ^ 2 * ‖A - Ā‖ ^ 2 := by
  let μ := stdGaussianFieldMatrix 𝕜 P.TotalIdx κ; let sketchLaw := μ.prod μ
  have hs_box : ∀ τ ∈ P.proc, P.nearDim τ + P.k τ + p ≤ Fintype.card κ :=
    fun _ hτ ↦ P.nearDim_add_k_add_le_of_minSampleWidth_le hs hτ
  have hae_pos : ∀ᵐ Ω ∂μ, ∀ τ ∈ P.proc, (P.nearTestBlock Ω τ * (P.nearTestBlock Ω τ)ᴴ).PosDef :=
    P.ae_posDef_nearTestBlock fun τ hτ ↦ by have := hs_box τ hτ; omega
  have hae_pair : ∀ᵐ ω ∂sketchLaw, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2 ≤
      (∑ τ : P.proc, P.boxRowErrSq p A ω.1 τ) + (∑ σ : P.proc, P.boxRowErrSq p Aᴴ ω.2 σ) := by
    filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae_pos,
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae_pos] with ω h1 h2
    exact P.frobenius_norm_sq_sub_singleLevelCompletedApprox_le p A ω.1 ω.2
      fun τ hτ ↦ ⟨h1 τ hτ, h2 τ hτ⟩
  have hmaj₁_int : Integrable (fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
      ∑ τ : P.proc, P.boxRowErrSq p A ω.1 τ) sketchLaw :=
    integrable_finsetSum Finset.univ fun τ _ ↦
      (P.integrable_boxRowErrSq A τ hp (hs_box τ.1 τ.2)).comp_fst μ
  have hmaj₂_int : Integrable (fun ω : Matrix P.TotalIdx κ 𝕜 × Matrix P.TotalIdx κ 𝕜 ↦
      ∑ σ : P.proc, P.boxRowErrSq p Aᴴ ω.2 σ) sketchLaw :=
    integrable_finsetSum Finset.univ fun σ _ ↦
      (P.integrable_boxRowErrSq Aᴴ σ hp (hs_box σ.1 σ.2)).comp_snd μ
  have hmaj_int := hmaj₁_int.add hmaj₂_int
  have hsq_int : Integrable
      (fun ω ↦ ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2) sketchLaw :=
    hmaj_int.mono' (P.measurable_norm_sub_singleLevelCompletedApprox p A).2.aestronglyMeasurable
      (hae_pair.mono fun _ hle ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle)
  refine ⟨hsq_int, (integral_mono_ae hsq_int hmaj_int hae_pair).trans ?_⟩
  dsimp only [Pi.add_apply]
  rw [integral_add hmaj₁_int hmaj₂_int, integral_prod _ hmaj₁_int, integral_prod _ hmaj₂_int]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum Finset.univ fun τ _ ↦ P.integrable_boxRowErrSq A τ hp (hs_box τ.1 τ.2),
    integral_finsetSum Finset.univ fun σ _ ↦ P.integrable_boxRowErrSq Aᴴ σ hp (hs_box σ.1 σ.2)]
  have hrow_le : ∑ τ : P.proc, ∫ Ω, P.boxRowErrSq p A Ω τ ∂μ ≤ (P.maxBeta p) ^ 2 * ‖A - Ā‖ ^ 2 := by
    refine (Finset.sum_le_sum fun τ _ ↦
      (P.integral_boxRowErrSq_le_of_mem_oneLevelClass A hĀ τ hp (hs_box τ.1 τ.2)).trans
        (mul_le_mul_of_nonneg_right (P.betaBox_sq_le_maxBeta_sq p τ.2) (sq_nonneg _))).trans ?_
    rw [← Finset.mul_sum, Finset.univ_eq_attach,
      Finset.sum_attach P.proc (fun τ ↦ ‖P.farRowBlock A τ - P.farRowBlock Ā τ‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (P.sum_frobenius_norm_sq_farRowBlock_sub_le A Ā) (sq_nonneg _)
  have hcol_le :
      ∑ σ : P.proc, ∫ Ψ, P.boxRowErrSq p Aᴴ Ψ σ ∂μ ≤ (P.maxBeta p) ^ 2 * ‖A - Ā‖ ^ 2 := by
    refine (Finset.sum_le_sum fun σ _ ↦
      (P.integral_boxRowErrSq_conjTranspose_le_of_mem_oneLevelClass A hĀ σ hp
        (hs_box σ.1 σ.2)).trans
        (mul_le_mul_of_nonneg_right (P.betaBox_sq_le_maxBeta_sq p σ.2) (sq_nonneg _))).trans ?_
    rw [← Finset.mul_sum, Finset.univ_eq_attach,
      Finset.sum_attach P.proc (fun σ ↦ ‖P.farColBlock A σ - P.farColBlock Ā σ‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (P.sum_frobenius_norm_sq_farColBlock_sub_le A Ā) (sq_nonneg _)
  linarith
/-- Integrability of the squared Frobenius error of `P.singleLevelCompletedApprox`. -/
theorem integrable_frobenius_norm_sq_sub_singleLevelCompletedApprox {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    Integrable (fun ω ↦ ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2)
      ((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) :=
  (P.integrable_and_integral_sq_sub_singleLevelCompletedApprox_le_of_mem A
    (P.zero_mem_oneLevelClass 𝕜) hp hs).1
/-- Integrability of the Frobenius error of `P.singleLevelCompletedApprox`. -/
theorem integrable_frobenius_norm_sub_singleLevelCompletedApprox {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    Integrable (fun ω ↦ ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖)
      ((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) :=
  (integrable_and_integral_le_sqrt_integral_sq
    (P.measurable_norm_sub_singleLevelCompletedApprox p A).1 (fun _ ↦ norm_nonneg _)
    (P.integrable_frobenius_norm_sq_sub_singleLevelCompletedApprox A hp hs)).1
/-- Expected squared Frobenius recovery error bound against any `Ā ∈ P.OneLevelClass 𝕜`. -/
theorem integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le_of_mem_oneLevelClass {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2
      ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) ≤
      2 * (P.maxBeta p) ^ 2 * ‖A - Ā‖ ^ 2 :=
  (P.integrable_and_integral_sq_sub_singleLevelCompletedApprox_le_of_mem A hĀ hp hs).2
/-- Expected squared Frobenius quasi-optimality bound against `P.oneLevelOpt A`. -/
theorem integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2
      ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) ≤
      2 * (P.maxBeta p) ^ 2 * (P.oneLevelOpt A) ^ 2 := by
  set I2 : ℝ := ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖ ^ 2
    ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ))
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hβ0 : P.maxBeta p = 0
  · have h0 := P.integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le_of_mem_oneLevelClass
      A (P.zero_mem_oneLevelClass 𝕜) hp hs
    change I2 ≤ _ at h0; rw [hβ0] at h0 ⊢; linarith
  · have hden_pos : 0 < 2 * (P.maxBeta p) ^ 2 :=
      mul_pos zero_lt_two (sq_pos_of_pos (lt_of_le_of_ne (P.maxBeta_nonneg p) (Ne.symm hβ0)))
    have hle_opt : Real.sqrt (I2 / (2 * (P.maxBeta p) ^ 2)) ≤ P.oneLevelOpt A := by
      rw [P.oneLevelOpt_def A]
      refine le_csInf ⟨‖A - 0‖, ⟨0, P.zero_mem_oneLevelClass 𝕜, rfl⟩⟩ fun _ ⟨Ā, hĀ, hEq⟩ ↦ ?_
      subst hEq; dsimp only; rw [← Real.sqrt_sq (norm_nonneg (A - Ā))]
      exact Real.sqrt_le_sqrt ((div_le_iff₀' hden_pos).mpr
        (P.integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le_of_mem_oneLevelClass
          A hĀ hp hs))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_opt 2
    rwa [Real.sq_sqrt (div_nonneg hI2_nn hden_pos.le), div_le_iff₀' hden_pos] at hsq
/-- Expected Frobenius recovery error bound against any `Ā ∈ P.OneLevelClass 𝕜`. -/
theorem oneLevel_recovery_expected_frobenius_le_of_mem_oneLevelClass {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜}
    (hĀ : Ā ∈ P.OneLevelClass 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖
      ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) ≤
      Real.sqrt 2 * P.maxBeta p * ‖A - Ā‖ := by
  refine (integrable_and_integral_le_sqrt_integral_sq
    (P.measurable_norm_sub_singleLevelCompletedApprox p A).1 (fun _ ↦ norm_nonneg _)
    (P.integrable_frobenius_norm_sq_sub_singleLevelCompletedApprox A hp hs)).2.trans ?_
  refine (Real.sqrt_le_sqrt
    (P.integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le_of_mem_oneLevelClass
      A hĀ hp hs)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
    Real.sqrt_sq (P.maxBeta_nonneg p), Real.sqrt_sq (norm_nonneg _)]
/-- Expected Frobenius quasi-optimality bound for one-level randomized recovery with sketch reuse:
`𝔼‖A - A_tilde‖_F ≤ √2 · maxBeta · opt(A)`. -/
theorem oneLevel_recovery_expected_frobenius_le {p : ℕ}
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (hp : 2 ≤ p) (hs : P.minSampleWidth p ≤ Fintype.card κ) :
    ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖
      ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) ≤
      Real.sqrt 2 * P.maxBeta p * P.oneLevelOpt A := by
  refine (integrable_and_integral_le_sqrt_integral_sq
    (P.measurable_norm_sub_singleLevelCompletedApprox p A).1 (fun _ ↦ norm_nonneg _)
    (P.integrable_frobenius_norm_sq_sub_singleLevelCompletedApprox A hp hs)).2.trans ?_
  refine (Real.sqrt_le_sqrt
    (P.integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le A hp hs)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
    Real.sqrt_sq (P.maxBeta_nonneg p), Real.sqrt_sq (P.oneLevelOpt_nonneg A)]
/-- Specialization of one-level expected Frobenius quasi-optimality when all boxes are compressed
(`P.proc = Finset.univ`). -/
theorem oneLevel_recovery_expected_frobenius_le_univ [Nonempty B] {p : ℕ}
    (hproc : P.proc = Finset.univ) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (hp : 2 ≤ p)
    (hs : (Finset.univ.sup' Finset.univ_nonempty fun τ ↦ P.nearDim τ + P.k τ + p) ≤
      Fintype.card κ) :
    ∫ ω, ‖A - P.singleLevelCompletedApprox p A ω.1 ω.2‖
      ∂((stdGaussianFieldMatrix 𝕜 P.TotalIdx κ).prod (stdGaussianFieldMatrix 𝕜 P.TotalIdx κ)) ≤
      Real.sqrt 2 * Finset.univ.sup' Finset.univ_nonempty (P.betaBox p) * P.oneLevelOpt A := by
  rw [← P.maxBeta_eq_univ_sup' p hproc]
  exact P.oneLevel_recovery_expected_frobenius_le A hp
    (by rwa [P.minSampleWidth_eq_univ_sup' p hproc])
end OneLevelQuasiOptimality
end BoxPartition
end Papers.arxiv_2610_04574
