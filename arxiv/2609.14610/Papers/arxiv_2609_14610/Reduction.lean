module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Phillips, "Two short proofs of
   incompatibility for correlation matrices", arXiv:2609.14610,
   https://arxiv.org/abs/2609.14610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.Statistics.Dependence.Concordance.SpearmanMatrix
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Decomposition Reduction for Correlation Matrices with Identical Marginals

This module formalizes Section 2 of Cedric Phillips,
*Two short proofs of incompatibility for correlation matrices* (`arXiv:2609.14610`):

1. **Standardized laws and achievable correlation sets**: `IsStandardizedLaw F` (probability
   measures on `ℝ` with finite second moment, mean `0`, and variance `1`) and
   `corrMatricesOfMarginal d F` (`S_d^F`), together with inclusion in `Matrix.elliptope d`
   (`P_d`), principal submatrix closure, and the exact identification
   `ProbabilityTheory.spearmanMatrices d = corrMatricesOfMarginal d stdUniformMeasure` where
   `stdUniformMeasure = TauCeti.Probability.uniformMeasure (-√3) (√3)`.
2. **Latent factor characterization**: For a standardized law `F` and a
   correlation matrix `R ∈ Matrix.elliptope d` with rank decomposition `R = A * Aᵀ`
   (`A : Matrix (Fin d) (Fin k) ℝ` of rank `k`), `R ∈ corrMatricesOfMarginal d F` if and only if
   there exists a random vector `V : Ω → Fin k → ℝ` with mean `0`, covariance `I_k`, and
   marginal laws `(A *ᵥ V) j ~ F` for all `j : Fin d`.
3. **Block-identity padding**: If
   `M ∈ Matrix.elliptope m \ corrMatricesOfMarginal m F` and `m ≤ d`, then
   `Matrix.blockDiagOne (d - m) M` lies in the elliptope of dimension `m + (d - m)` outside
   `corrMatricesOfMarginal (m + (d - m)) F`, so `corrMatricesOfMarginal d F ≠ Matrix.elliptope d`.

## Main declarations

* `Papers.arxiv_2609_14610.IsStandardizedLaw`: predicate asserting that a Borel measure on `ℝ`
  is a probability measure with finite second moment, mean `0`, and variance `1`.
* `Papers.arxiv_2609_14610.corrMatricesOfMarginal`: set `S_d^F` of `d × d` correlation
  matrices realized by random vectors with all coordinate marginals distributed as `F`.
* `Papers.arxiv_2609_14610.corrMatricesOfMarginal_subset_elliptope`: inclusion `S_d^F ⊆ P_d`
  for standardized `F`.
* `Papers.arxiv_2609_14610.stdUniformMeasure`,
  `Papers.arxiv_2609_14610.isStandardizedLaw_stdUniformMeasure`,
  `Papers.arxiv_2609_14610.integral_pow_four_stdUniformMeasure`,
  `Papers.arxiv_2609_14610.spearmanMatrices_eq_corrMatricesOfMarginal`: standardized uniform law
  on `[-√3, √3]`, its fourth moment `9 / 5`, and `S_d = S_d^u`.
* `Papers.arxiv_2609_14610.IsLatentStandardizedFactor`,
  `Papers.arxiv_2609_14610.mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor`:
  rank-decomposition characterization.
* `Papers.arxiv_2609_14610.blockDiagOne_mem_elliptope_diff_corrMatricesOfMarginal`,
  `Papers.arxiv_2609_14610.exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le`:
  preservation of incompatibility under block-identity extension.

## Source correspondence

* Section 2, `\label{lem:www}`:
  `IsLatentStandardizedFactor`, `mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor`.
* Section 2, `\label{lem:pad}`:
  `blockDiagOne_mem_elliptope_diff_corrMatricesOfMarginal`,
  `exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_14610

/-! ### 1. Standardized univariate laws -/

section StandardizedLaw

/-- A probability measure `F` on `ℝ` is **standardized** if it has finite second moment, mean
`0`, and variance `1`. -/
def IsStandardizedLaw (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧
    MemLp (id : ℝ → ℝ) 2 F ∧
    ∫ x, x ∂F = 0 ∧
    ∫ x, x ^ 2 ∂F = 1

/-- Definitional unfolding of `IsStandardizedLaw`. -/
theorem isStandardizedLaw_def (F : Measure ℝ) :
    IsStandardizedLaw F ↔
      IsProbabilityMeasure F ∧
        MemLp (id : ℝ → ℝ) 2 F ∧
        ∫ x, x ∂F = 0 ∧
        ∫ x, x ^ 2 ∂F = 1 :=
  Iff.rfl

/-- Characterization of `IsStandardizedLaw`. -/
@[simp, grind =]
theorem isStandardizedLaw_iff {F : Measure ℝ} :
    IsStandardizedLaw F ↔
      IsProbabilityMeasure F ∧
        MemLp (id : ℝ → ℝ) 2 F ∧
        ∫ x, x ∂F = 0 ∧
        ∫ x, x ^ 2 ∂F = 1 :=
  Iff.rfl

theorem IsStandardizedLaw.isProbabilityMeasure {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    IsProbabilityMeasure F :=
  hF.1

theorem IsStandardizedLaw.memLp_id {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    MemLp (id : ℝ → ℝ) 2 F :=
  hF.2.1

theorem IsStandardizedLaw.integrable_id {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    Integrable (fun x : ℝ ↦ x) F := by
  have _ : IsProbabilityMeasure F := hF.isProbabilityMeasure
  exact hF.memLp_id.integrable one_le_two

theorem IsStandardizedLaw.integrable_sq {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    Integrable (fun x : ℝ ↦ x ^ 2) F := by
  have hmul : Integrable (fun x : ℝ ↦ id x * id x) F :=
    hF.memLp_id.integrable_mul hF.memLp_id
  simpa only [id_eq, sq] using hmul

theorem IsStandardizedLaw.integral_id {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    ∫ x, x ∂F = 0 :=
  hF.2.2.1

theorem IsStandardizedLaw.integral_sq {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    ∫ x, x ^ 2 ∂F = 1 :=
  hF.2.2.2

theorem IsStandardizedLaw.variance_id {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    Var[id; F] = 1 := by
  have _ : IsProbabilityMeasure F := hF.isProbabilityMeasure
  rw [variance_eq_sub hF.memLp_id]
  simp only [Pi.pow_apply, id_eq, hF.integral_id, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact hF.integral_sq

/-- If `X : Ω → ℝ` has standardized law `F` under `P`, then `X` belongs to `L²(P)`, has mean `0`,
and has second moment `1`. -/
theorem IsStandardizedLaw.memLp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : IsStandardizedLaw F) {X : Ω → ℝ} (hX : HasLaw X F P) :
    MemLp X 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
    (hX.map_eq ▸ hF.memLp_id)

theorem IsStandardizedLaw.integral_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : IsStandardizedLaw F) {X : Ω → ℝ} (hX : HasLaw X F P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : (∫ x, id x ∂(P.map X)) = ∫ ω, id (X ω) ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  simp only [id_eq] at h1
  rw [← h1, hX.map_eq, hF.integral_id]

theorem IsStandardizedLaw.integral_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : IsStandardizedLaw F) {X : Ω → ℝ} (hX : HasLaw X F P) :
    ∫ ω, (X ω) ^ 2 ∂P = 1 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map X) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hmeas, hX.map_eq, hF.integral_sq]

end StandardizedLaw

/-! ### 2. Achievable correlation matrices for a fixed marginal law -/

section CorrMatricesOfMarginal

/-- The set `S_d^F` of `d × d` correlation matrices realized by `d`-dimensional random vectors
whose coordinate marginals all have distribution `F`. -/
def corrMatricesOfMarginal (d : ℕ) (F : Measure ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ X : Ω → Fin d → ℝ,
      (∀ i, HasLaw (fun ω ↦ X ω i) F P) ∧
      ∀ i j, ∫ ω, X ω i * X ω j ∂P = R i j}

/-- Definitional unfolding of `corrMatricesOfMarginal`. -/
theorem corrMatricesOfMarginal_def (d : ℕ) (F : Measure ℝ) :
    corrMatricesOfMarginal d F =
      {R | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Ω → Fin d → ℝ,
          (∀ i, HasLaw (fun ω ↦ X ω i) F P) ∧
          ∀ i j, ∫ ω, X ω i * X ω j ∂P = R i j} :=
  rfl

/-- Membership characterization for `corrMatricesOfMarginal`. -/
@[simp, grind =]
theorem mem_corrMatricesOfMarginal_iff {d : ℕ} {F : Measure ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ corrMatricesOfMarginal d F ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Ω → Fin d → ℝ,
          (∀ i, HasLaw (fun ω ↦ X ω i) F P) ∧
          ∀ i j, ∫ ω, X ω i * X ω j ∂P = R i j :=
  Iff.rfl

/-- Universe-polymorphic realization: any random vector `X : Ω → Fin d → ℝ` on an arbitrary
probability space `(Ω, P)` with all marginals distributed as `F` realizes its second-moment
matrix in `corrMatricesOfMarginal d F`. -/
theorem mem_corrMatricesOfMarginal_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {F : Measure ℝ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, HasLaw (fun ω ↦ X ω i) F P) :
    (Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂P) ∈ corrMatricesOfMarginal d F := by
  have hX_aem : AEMeasurable X P := aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
  have hmap_prob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
  refine ⟨Fin d → ℝ, inferInstance, P.map X, hmap_prob, fun v ↦ v, fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX_aem]
    exact (hX i).map_eq
  · have hmeas : AEStronglyMeasurable (fun v : Fin d → ℝ ↦ v i * v j) (P.map X) :=
      ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
    simpa only [Matrix.of_apply] using integral_map hX_aem hmeas

/-- For any standardized law `F`, every achievable correlation matrix in
`corrMatricesOfMarginal d F` belongs to the elliptope `Matrix.elliptope d`. -/
theorem corrMatricesOfMarginal_subset_elliptope {d : ℕ} {F : Measure ℝ}
    (hF : IsStandardizedLaw F) :
    corrMatricesOfMarginal d F ⊆ Matrix.elliptope d := by
  rintro R ⟨Ω, _, P, hP, X, hX, hR⟩
  have hLp : ∀ i : Fin d, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ hF.memLp_of_hasLaw (hX i)
  have hInt : ∀ i j : Fin d, Integrable (fun ω ↦ X ω i * X ω j) P :=
    fun i j ↦ (hLp i).integrable_mul (hLp j)
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    rw [Matrix.transpose_apply, ← hR i j, ← hR j i]
    exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  · have h_entry : ∀ i j : Fin d,
        x i * (R i j * x j) = ∫ ω, (x i * X ω i) * (x j * X ω j) ∂P := fun i j ↦ by
      rw [← hR i j]
      calc x i * ((∫ ω, X ω i * X ω j ∂P) * x j)
          = (x i * x j) * ∫ ω, X ω i * X ω j ∂P := by ring
        _ = ∫ ω, (x i * x j) * (X ω i * X ω j) ∂P := (integral_const_mul _ _).symm
        _ = ∫ ω, (x i * X ω i) * (x j * X ω j) ∂P :=
            integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hquad : star x ⬝ᵥ (R *ᵥ x) = ∫ ω, (∑ i : Fin d, x i * X ω i) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      simp_rw [h_entry]
      have hrow : ∀ i : Fin d, (∑ j : Fin d, ∫ ω, (x i * X ω i) * (x j * X ω j) ∂P) =
          ∫ ω, ∑ j : Fin d, (x i * X ω i) * (x j * X ω j) ∂P := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦
          ((hInt i j).const_mul (x i * x j)).congr (.of_forall fun ω ↦ by ring)).symm
      simp_rw [hrow]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hInt i j).const_mul (x i * x j)).congr (.of_forall fun ω ↦ by ring)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  · rw [← hR i i]
    have hsq : (∫ ω, X ω i * X ω i ∂P) = ∫ ω, (X ω i) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ (sq _).symm)
    rw [hsq, hF.integral_sq_of_hasLaw (hX i)]

/-- Principal submatrix closure of `corrMatricesOfMarginal`. -/
theorem submatrix_mem_corrMatricesOfMarginal {m d : ℕ} {F : Measure ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ corrMatricesOfMarginal d F) (e : Fin m → Fin d) :
    R.submatrix e e ∈ corrMatricesOfMarginal m F := by
  rcases hR with ⟨Ω, mΩ, P, hP, X, hX, hR⟩
  exact ⟨Ω, mΩ, P, hP, fun ω r ↦ X ω (e r), fun r ↦ hX (e r), fun r s ↦ hR (e r) (e s)⟩

/-- Reindexing along an equivalence preserves `corrMatricesOfMarginal`. -/
theorem reindex_mem_corrMatricesOfMarginal {m d : ℕ} {F : Measure ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R ∈ corrMatricesOfMarginal m F) (e : Fin m ≃ Fin d) :
    R.reindex e e ∈ corrMatricesOfMarginal d F := by
  simpa only [Matrix.reindex_apply] using submatrix_mem_corrMatricesOfMarginal hR e.symm

/-- For any standardized law `F`, the set `corrMatricesOfMarginal d F` (`S_d^F`) is convex. -/
theorem convex_corrMatricesOfMarginal {d : ℕ} {F : Measure ℝ} (hF : IsStandardizedLaw F) :
    Convex ℝ (corrMatricesOfMarginal d F) := by
  rintro R₁ ⟨Ω₁, _, P₁, hP₁, X₁, hX₁, hR₁⟩ R₂ ⟨Ω₂, _, P₂, hP₂, X₂, hX₂, hR₂⟩ a b ha hb hab
  have hX₁_aem : AEMeasurable X₁ P₁ := aemeasurable_pi_iff.mpr fun i ↦ (hX₁ i).aemeasurable
  have hX₂_aem : AEMeasurable X₂ P₂ := aemeasurable_pi_iff.mpr fun i ↦ (hX₂ i).aemeasurable
  let μ₁ : Measure (Fin d → ℝ) := P₁.map X₁
  let μ₂ : Measure (Fin d → ℝ) := P₂.map X₂
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hX₁_aem).mpr inferInstance
  have _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hX₂_aem).mpr inferInstance
  let μ : Measure (Fin d → ℝ) := ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hlaw₁ : ∀ i : Fin d, HasLaw (fun v : Fin d → ℝ ↦ v i) F μ₁ := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX₁_aem]
    exact (hX₁ i).map_eq
  have hlaw₂ : ∀ i : Fin d, HasLaw (fun v : Fin d → ℝ ↦ v i) F μ₂ := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX₂_aem]
    exact (hX₂ i).map_eq
  refine ⟨Fin d → ℝ, inferInstance, μ, hμ_prob, fun v ↦ v, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hm : Measurable (fun v : Fin d → ℝ ↦ v i) := measurable_pi_apply i
    refine ⟨hm.aemeasurable, ?_⟩
    simp only [μ]
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, (hlaw₁ i).map_eq, (hlaw₂ i).map_eq,
      ← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
  · have hm_ij : ∀ ν : Measure (Fin d → ℝ),
        AEStronglyMeasurable (fun v : Fin d → ℝ ↦ v i * v j) ν :=
      fun _ ↦ ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
    have hint₁ : Integrable (fun v : Fin d → ℝ ↦ v i * v j) μ₁ :=
      (hF.memLp_of_hasLaw (hlaw₁ i)).integrable_mul (hF.memLp_of_hasLaw (hlaw₁ j))
    have hint₂ : Integrable (fun v : Fin d → ℝ ↦ v i * v j) μ₂ :=
      (hF.memLp_of_hasLaw (hlaw₂ i)).integrable_mul (hF.memLp_of_hasLaw (hlaw₂ j))
    have hμ₁_eq : (∫ v : Fin d → ℝ, v i * v j ∂μ₁) = R₁ i j := by
      rw [integral_map hX₁_aem (hm_ij μ₁), hR₁ i j]
    have hμ₂_eq : (∫ v : Fin d → ℝ, v i * v j ∂μ₂) = R₂ i j := by
      rw [integral_map hX₂_aem (hm_ij μ₂), hR₂ i j]
    simp only [μ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
        (hint₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, hμ₁_eq, hμ₂_eq]

end CorrMatricesOfMarginal

/-! ### 3. Standardized uniform law and Spearman rank correlation matrices -/

section StandardizedUniform

/-- The standardized uniform probability law `u` on `[-√3, √3]`. -/
def stdUniformMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)

/-- Definitional unfolding of `stdUniformMeasure`. -/
theorem stdUniformMeasure_def :
    stdUniformMeasure = TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3) :=
  rfl

private lemma neg_sqrt_three_lt_sqrt_three : -Real.sqrt 3 < Real.sqrt 3 := by
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

instance instIsProbabilityMeasureStdUniformMeasure : IsProbabilityMeasure stdUniformMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three

/-- The uniform distribution on `[-√3, √3]` is standardized: mean `0` and variance `1`. -/
theorem isStandardizedLaw_stdUniformMeasure : IsStandardizedLaw stdUniformMeasure := by
  have hU : pdf.IsUniform (id : ℝ → ℝ) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))
      stdUniformMeasure :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure _ _).mpr HasLaw.id
  refine ⟨inferInstance, hU.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2, ?_, ?_⟩
  · rw [stdUniformMeasure,
      TauCeti.Probability.integral_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
    ring
  · have hvar : Var[id; stdUniformMeasure] = 1 := by
      rw [stdUniformMeasure,
        TauCeti.Probability.variance_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
      have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 3 - -Real.sqrt 3) ^ 2 / 12
          = 4 * (Real.sqrt 3) ^ 2 / 12 := by ring
        _ = 1 := by rw [hsq]; norm_num
    have hmean : ∫ x, x ∂stdUniformMeasure = 0 := by
      rw [stdUniformMeasure,
        TauCeti.Probability.integral_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
      ring
    rw [variance_eq_sub (hU.memLp_of_Icc neg_sqrt_three_lt_sqrt_three 2)] at hvar
    simp only [Pi.pow_apply, id_eq, hmean, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at hvar
    exact hvar

/-- The fourth moment of the standardized uniform law on `[-√3, √3]` equals `(√3)^4 / 5 = 9 / 5`. -/
theorem integral_pow_four_stdUniformMeasure :
    ∫ x, x ^ 4 ∂stdUniformMeasure = 9 / 5 := by
  have hle : -Real.sqrt 3 ≤ Real.sqrt 3 := neg_sqrt_three_lt_sqrt_three.le
  rw [stdUniformMeasure, TauCeti.Probability.integral_uniformMeasure hle]
  have hint : (∫ x in (-Real.sqrt 3)..(Real.sqrt 3), x ^ 4) =
      ((Real.sqrt 3) ^ (4 + 1) - (-Real.sqrt 3) ^ (4 + 1)) / ((4 : ℕ) + 1) :=
    integral_pow 4
  rw [hint]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hpow5 : (Real.sqrt 3) ^ 5 = 9 * Real.sqrt 3 := by
    calc (Real.sqrt 3) ^ 5 = ((Real.sqrt 3) ^ 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [hsq]; norm_num
  have hneg5 : (-Real.sqrt 3) ^ 5 = -(9 * Real.sqrt 3) := by
    rw [Odd.neg_pow (by decide : Odd 5), hpow5]
  norm_num at hpow5 hneg5 ⊢
  rw [hpow5, hneg5]
  field_simp [hne]
  norm_num

/-- Spearman rank correlation matrices coincide with achievable correlation matrices for the
standardized uniform law `u` on `[-√3, √3]` (`S_d = S_d^u`). -/
theorem spearmanMatrices_eq_corrMatricesOfMarginal (d : ℕ) :
    ProbabilityTheory.spearmanMatrices d = corrMatricesOfMarginal d stdUniformMeasure := by
  ext R
  rw [ProbabilityTheory.mem_spearmanMatrices_iff_exists_uniform_neg_sqrt_three,
    mem_corrMatricesOfMarginal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, mΩ, P, hP, Y, hY, hR⟩
    exact ⟨Ω, mΩ, P, hP, Y,
      fun i ↦ (isUniform_Icc_iff_hasLaw_uniformMeasure _ _).mp (hY i), hR⟩
  · rintro ⟨Ω, mΩ, P, hP, Y, hY, hR⟩
    exact ⟨Ω, mΩ, P, hP, Y,
      fun i ↦ (isUniform_Icc_iff_hasLaw_uniformMeasure _ _).mpr (hY i), hR⟩

end StandardizedUniform

/-! ### 4. Rank-decomposition reduction -/

section RankDecompositionReduction

/-- A random vector `V : Ω → Fin k → ℝ` under `P` is a **standardized latent factor** for
`A : Matrix (Fin d) (Fin k) ℝ` with marginal law `F` if `V` has `L²(P)` coordinates with mean `0`
and second-moment/covariance matrix `I_k`, and `(A *ᵥ V) j ~ F` for every `j : Fin d`. -/
def IsLatentStandardizedFactor {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    (F : Measure ℝ) (A : Matrix (Fin d) (Fin k) ℝ) (V : Ω → Fin k → ℝ) (P : Measure Ω) : Prop :=
  (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
    (∀ s, ∫ ω, V ω s ∂P = 0) ∧
    (∀ s t, ∫ ω, V ω s * V ω t ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
    (∀ j, HasLaw (fun ω ↦ (A *ᵥ V ω) j) F P)

/-- Definitional unfolding of `IsLatentStandardizedFactor`. -/
theorem isLatentStandardizedFactor_def {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    (F : Measure ℝ) (A : Matrix (Fin d) (Fin k) ℝ) (V : Ω → Fin k → ℝ) (P : Measure Ω) :
    IsLatentStandardizedFactor F A V P ↔
      (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
        (∀ s, ∫ ω, V ω s ∂P = 0) ∧
        (∀ s t, ∫ ω, V ω s * V ω t ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
        (∀ j, HasLaw (fun ω ↦ (A *ᵥ V ω) j) F P) :=
  Iff.rfl

/-- Characterization of `IsLatentStandardizedFactor`. -/
@[simp, grind =]
theorem isLatentStandardizedFactor_iff {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {F : Measure ℝ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ} {P : Measure Ω} :
    IsLatentStandardizedFactor F A V P ↔
      (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
        (∀ s, ∫ ω, V ω s ∂P = 0) ∧
        (∀ s t, ∫ ω, V ω s * V ω t ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
        (∀ j, HasLaw (fun ω ↦ (A *ᵥ V ω) j) F P) :=
  Iff.rfl

/-- Equivalence between identity second-moment matrix and identity covariance matrix for centered
`L²` random vectors. -/
theorem isLatentStandardizedFactor_iff_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
    {F : Measure ℝ} {A : Matrix (Fin d) (Fin k) ℝ} {V : Ω → Fin k → ℝ} :
    IsLatentStandardizedFactor F A V P ↔
      (∀ s, MemLp (fun ω ↦ V ω s) 2 P) ∧
        (∀ s, ∫ ω, V ω s ∂P = 0) ∧
        (∀ s t, cov[fun ω ↦ V ω s, fun ω ↦ V ω t; P] = (1 : Matrix (Fin k) (Fin k) ℝ) s t) ∧
        (∀ j, HasLaw (fun ω ↦ (A *ᵥ V ω) j) F P) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun s t ↦ ?_, h.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, fun s t ↦ ?_, h.2.2.2⟩⟩
  · rw [covariance_eq_sub (h.1 s) (h.1 t), h.2.1 s, h.2.1 t]
    simpa only [Pi.mul_apply, mul_zero, sub_zero] using h.2.2.1 s t
  · have hcov := h.2.2.1 s t
    rw [covariance_eq_sub (h.1 s) (h.1 t), h.2.1 s, h.2.1 t] at hcov
    simpa only [Pi.mul_apply, mul_zero, sub_zero] using hcov

private lemma memLp_mulVec_apply {Ω d k : Type*} [MeasurableSpace Ω] [Fintype k]
    {P : Measure Ω} (B : Matrix d k ℝ) {Y : Ω → k → ℝ}
    (hY : ∀ j : k, MemLp (fun ω ↦ Y ω j) 2 P) (s : d) :
    MemLp (fun ω ↦ (B *ᵥ Y ω) s) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hY j).const_mul (B s j)

private lemma integral_mulVec_apply_eq_zero {Ω d k : Type*} [MeasurableSpace Ω] [Fintype k]
    {P : Measure Ω} (B : Matrix d k ℝ) {Y : Ω → k → ℝ}
    (hInt : ∀ j : k, Integrable (fun ω ↦ Y ω j) P)
    (hZero : ∀ j : k, ∫ ω, Y ω j ∂P = 0) (s : d) :
    ∫ ω, (B *ᵥ Y ω) s ∂P = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt j).const_mul (B s j)]
  simp [integral_const_mul, hZero]

private lemma integral_mulVec_mul_mulVec {Ω m n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} (B : Matrix m n ℝ) {Y : Ω → n → ℝ}
    (hY : ∀ j : n, MemLp (fun ω ↦ Y ω j) 2 P) (s t : m) :
    ∫ ω, (B *ᵥ Y ω) s * (B *ᵥ Y ω) t ∂P =
      ∑ i : n, ∑ j : n, B s i * (∫ ω, Y ω i * Y ω j ∂P) * B t j := by
  have hInt : ∀ i j : n, Integrable (fun ω ↦ Y ω i * Y ω j) P :=
    fun i j ↦ (hY i).integrable_mul (hY j)
  have hexp : (fun ω : Ω ↦ (B *ᵥ Y ω) s * (B *ᵥ Y ω) t) =
      fun ω ↦ ∑ i : n, ∑ j : n, (B s i * B t j) * (Y ω i * Y ω j) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hInt i j).const_mul (B s i * B t j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt i j).const_mul (B s i * B t j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

private lemma isUnit_det_transpose_mul_self_of_isRankDecomposition {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hdec : R.IsRankDecomposition A) :
    IsUnit (Aᵀ * A).det := by
  have hrk : k ≤ (Aᵀ * A).rank := by
    have hconj : Aᵀ * A = Aᴴ * A := by simp
    rw [hconj, Matrix.rank_conjTranspose_mul_self, hdec.rank_right]
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk
  let er : Equiv.Perm (Fin k) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  let ec : Equiv.Perm (Fin k) := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
  have hsub : (Aᵀ * A).submatrix r c = ((Aᵀ * A).submatrix er id).submatrix id ec := by
    ext i j
    rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute] at hdet
  have hne : (Aᵀ * A).det ≠ 0 := by
    intro h0
    simp [h0] at hdet
  exact isUnit_iff_ne_zero.mpr hne

/-- **Rank-decomposition reduction**: Let `F` be standardized, let
`R ∈ Matrix.elliptope d` have rank `k`, and let `A : Matrix (Fin d) (Fin k) ℝ` be a rank
decomposition of `R` (`R = A * Aᵀ` and `A.rank = k`). Then `R ∈ corrMatricesOfMarginal d F` if
and only if there exists a random vector `V` in `ℝ^k` with mean `0`, covariance `I_k`, and
`(A *ᵥ V) j ~ F` for every `j : Fin d`. -/
theorem mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor {d k : ℕ}
    {F : Measure ℝ} (hF : IsStandardizedLaw F) {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} (hdec : R.IsRankDecomposition A) :
    R ∈ corrMatricesOfMarginal d F ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ V : Ω → Fin k → ℝ,
          IsLatentStandardizedFactor F A V P := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, mΩ, P, hP, Y, hY, hR⟩
    have hYLp : ∀ j : Fin d, MemLp (fun ω ↦ Y ω j) 2 P := fun j ↦ hF.memLp_of_hasLaw (hY j)
    have hYZero : ∀ j : Fin d, ∫ ω, Y ω j ∂P = 0 := fun j ↦ hF.integral_of_hasLaw (hY j)
    have hdet : IsUnit (Aᵀ * A).det := isUnit_det_transpose_mul_self_of_isRankDecomposition hdec
    let A_plus : Matrix (Fin k) (Fin d) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
    have hleftInv : A_plus * A = 1 := by
      calc A_plus * A = (Aᵀ * A)⁻¹ * (Aᵀ * A) := by simp only [A_plus, Matrix.mul_assoc]
        _ = 1 := Matrix.nonsing_inv_mul _ hdet
    let P_proj : Matrix (Fin d) (Fin d) ℝ := A * A_plus
    have hPA : P_proj * A = A := by
      simp only [P_proj, Matrix.mul_assoc, hleftInv, Matrix.mul_one]
    have hPsymm : P_projᵀ = P_proj := by
      have hinvT : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv]
        congr 1
        simp [Matrix.transpose_mul]
      simp only [P_proj, A_plus, Matrix.transpose_mul, Matrix.transpose_transpose, hinvT,
        Matrix.mul_assoc]
    have hPidem : P_proj * P_proj = P_proj := by
      calc P_proj * P_proj = (P_proj * A) * A_plus := by simp only [P_proj, Matrix.mul_assoc]
        _ = P_proj := by rw [hPA]
    let Q_proj : Matrix (Fin d) (Fin d) ℝ := 1 - P_proj
    have hQA : Q_proj * A = 0 := by
      simp [Q_proj, Matrix.sub_mul, hPA]
    have hQR : Q_proj * R = 0 := by
      rw [hdec.eq_mul_transpose, ← Matrix.mul_assoc, hQA, Matrix.zero_mul]
    have hQsq : Q_projᵀ * Q_proj = Q_proj := by
      calc Q_projᵀ * Q_proj = (1 - P_projᵀ) * (1 - P_proj) := by simp [Q_proj]
        _ = (1 - P_proj) * (1 - P_proj) := by rw [hPsymm]
        _ = 1 - P_proj - P_proj + P_proj * P_proj := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
        _ = Q_proj := by rw [hPidem]; simp only [Q_proj]; abel
    let V : Ω → Fin k → ℝ := fun ω ↦ A_plus *ᵥ Y ω
    have hVLp : ∀ s : Fin k, MemLp (fun ω ↦ V ω s) 2 P :=
      fun s ↦ memLp_mulVec_apply A_plus hYLp s
    have hVZero : ∀ s : Fin k, ∫ ω, V ω s ∂P = 0 :=
      fun s ↦ integral_mulVec_apply_eq_zero A_plus
        (fun j ↦ (hYLp j).integrable one_le_two) hYZero s
    have hVCov : ∀ s t : Fin k, ∫ ω, V ω s * V ω t ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) s t := by
      intro s t
      rw [integral_mulVec_mul_mulVec A_plus hYLp s t]
      simp_rw [hR]
      have hmat : (∑ i : Fin d, ∑ j : Fin d, A_plus s i * R i j * A_plus t j) =
          (A_plus * R * A_plusᵀ) s t := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hmat, hdec.eq_mul_transpose]
      have hprod : A_plus * (A * Aᵀ) * A_plusᵀ = 1 := by
        calc A_plus * (A * Aᵀ) * A_plusᵀ
            = (A_plus * A) * (A_plus * A)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hleftInv, Matrix.transpose_one, Matrix.mul_one]
      rw [hprod]
    have hDiff : ∀ ω : Ω, Y ω - A *ᵥ V ω = Q_proj *ᵥ Y ω := by
      intro ω
      simp only [Q_proj, V, Matrix.sub_mulVec, Matrix.one_mulVec, P_proj, Matrix.mulVec_mulVec]
    have hNormSqZero : ∫ ω, ∑ j : Fin d, (Y ω j - (A *ᵥ V ω) j) ^ 2 ∂P = 0 := by
      have h_id : ∀ ω : Ω, ∑ j : Fin d, (Y ω j - (A *ᵥ V ω) j) ^ 2 =
          ∑ j : Fin d, (Q_proj *ᵥ Y ω) j * (Q_proj *ᵥ Y ω) j := by
        intro ω
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : Y ω j - (A *ᵥ V ω) j = (Q_proj *ᵥ Y ω) j := congrFun (hDiff ω) j
        rw [hj, sq]
      simp_rw [h_id]
      have hIntQ : ∀ j : Fin d, Integrable (fun ω ↦ (Q_proj *ᵥ Y ω) j * (Q_proj *ᵥ Y ω) j) P :=
        fun j ↦ (memLp_mulVec_apply Q_proj hYLp j).integrable_mul
          (memLp_mulVec_apply Q_proj hYLp j)
      rw [integral_finsetSum Finset.univ fun j _ ↦ hIntQ j]
      simp_rw [integral_mulVec_mul_mulVec Q_proj hYLp, hR]
      have htrace : (∑ j : Fin d, ∑ i₁ : Fin d, ∑ i₂ : Fin d,
          Q_proj j i₁ * R i₁ i₂ * Q_proj j i₂) = Matrix.trace (Q_proj * R) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        calc ∑ j : Fin d, ∑ i₁ : Fin d, ∑ i₂ : Fin d, Q_proj j i₁ * R i₁ i₂ * Q_proj j i₂
            = ∑ i₁ : Fin d, ∑ i₂ : Fin d, (∑ j : Fin d, Q_projᵀ i₂ j * Q_proj j i₁) * R i₁ i₂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.transpose_apply]
              ring
          _ = ∑ i₁ : Fin d, ∑ i₂ : Fin d, (Q_projᵀ * Q_proj) i₂ i₁ * R i₁ i₂ := by
              simp only [Matrix.mul_apply]
          _ = ∑ i₁ : Fin d, ∑ i₂ : Fin d, Q_proj i₂ i₁ * R i₁ i₂ := by
              simp_rw [hQsq]
          _ = ∑ i₂ : Fin d, ∑ i₁ : Fin d, Q_proj i₂ i₁ * R i₁ i₂ := Finset.sum_comm
      rw [htrace, hQR, Matrix.trace_zero]
    have hNonneg : ∀ ω : Ω, 0 ≤ ∑ j : Fin d, (Y ω j - (A *ᵥ V ω) j) ^ 2 :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hIntSum : Integrable (fun ω ↦ ∑ j : Fin d, (Y ω j - (A *ᵥ V ω) j) ^ 2) P :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hYLp j).sub (memLp_mulVec_apply A hVLp j)).integrable_sq
    have hae : ∀ᵐ ω ∂P, ∑ j : Fin d, (Y ω j - (A *ᵥ V ω) j) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg hNonneg hIntSum).mp hNormSqZero
    refine ⟨Ω, mΩ, P, hP, V, hVLp, hVZero, hVCov, fun j ↦ ?_⟩
    have hae_j : (fun ω ↦ (A *ᵥ V ω) j) =ᵐ[P] (fun ω ↦ Y ω j) := by
      filter_upwards [hae] with ω hω
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (Y ω i - (A *ᵥ V ω) i)).mp
        hω j (Finset.mem_univ j)
      linarith [sq_eq_zero_iff.mp hsq0]
    exact (hY j).congr hae_j
  · rintro ⟨Ω, mΩ, P, hP, V, hVLp, _, hVCov, hAV⟩
    refine ⟨Ω, mΩ, P, hP, fun ω ↦ A *ᵥ V ω, hAV, fun i j ↦ ?_⟩
    rw [integral_mulVec_mul_mulVec A hVLp i j]
    simp_rw [hVCov]
    have hmat : (∑ s : Fin k, ∑ t : Fin k,
        A i s * (1 : Matrix (Fin k) (Fin k) ℝ) s t * A j t) = (A * Aᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        rw [Matrix.one_apply_ne (Ne.symm hts), mul_zero, zero_mul]
      · intro hs
        exact False.elim (hs (Finset.mem_univ s))
    rw [hmat, ← hdec.eq_mul_transpose]

end RankDecompositionReduction

/-! ### 5. Block-identity padding -/

section BlockPadding

/-- **Block-identity padding**: If
`M ∈ Matrix.elliptope m \ corrMatricesOfMarginal m F`, then `Matrix.blockDiagOne r M` lies in
`Matrix.elliptope (m + r) \ corrMatricesOfMarginal (m + r) F`. -/
theorem blockDiagOne_mem_elliptope_diff_corrMatricesOfMarginal {m : ℕ} (r : ℕ)
    {F : Measure ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.elliptope m \ corrMatricesOfMarginal m F) :
    Matrix.blockDiagOne r M ∈
      Matrix.elliptope (m + r) \ corrMatricesOfMarginal (m + r) F := by
  refine ⟨Matrix.blockDiagOne_mem_elliptope hM.1, fun hmem ↦ hM.2 ?_⟩
  have hsub := submatrix_mem_corrMatricesOfMarginal hmem (Fin.castAdd r)
  rwa [Matrix.blockDiagOne_submatrix_castAdd] at hsub

/-- Dimension-monotone incompatibility: for any standardized law `F`, if
`corrMatricesOfMarginal m F ≠ Matrix.elliptope m` and `m ≤ d`, then
`corrMatricesOfMarginal d F ≠ Matrix.elliptope d`. -/
theorem exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le {m d : ℕ} (hmd : m ≤ d)
    {F : Measure ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.elliptope m \ corrMatricesOfMarginal m F) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, R ∈ Matrix.elliptope d ∧ R ∉ corrMatricesOfMarginal d F := by
  have hpad := blockDiagOne_mem_elliptope_diff_corrMatricesOfMarginal (d - m) hM
  let e : Fin (m + (d - m)) ≃ Fin d := finCongr (Nat.add_sub_of_le hmd)
  refine ⟨(Matrix.blockDiagOne (d - m) M).reindex e e, ?_, ?_⟩
  · exact ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr hpad.1.1,
      (Matrix.isStandardized_reindex_iff e).mpr hpad.1.2⟩
  · intro hmem
    have hback := reindex_mem_corrMatricesOfMarginal hmem e.symm
    have heq : ((Matrix.blockDiagOne (d - m) M).reindex e e).reindex e.symm e.symm =
        Matrix.blockDiagOne (d - m) M := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [heq] at hback
    exact hpad.2 hback

end BlockPadding

end Papers.arxiv_2609_14610

end
