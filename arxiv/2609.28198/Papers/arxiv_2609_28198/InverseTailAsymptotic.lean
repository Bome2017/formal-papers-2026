module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2609_28198.Defs

import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
import PaperLib.Probability.RandomMatrix.GaussianMatrixSVD
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2609_28198.SquareHardEdge

/-!
# Specialized Gaussian Inverse-Tail Asymptotic and Threshold Stability

Complete formalization of Section 9.1 (Lemma `lem:specialized-inverse-tail`,
Lemma `lem:inverse-tail-threshold-shift`, and Corollary `cor:random-threshold-inverse-tail`),
together with explicit finite-sample quantitative bounds for use in the central-overlap
linearization of Christian E. Häggblom, "Gaussian Critical-Threshold Instability in Real Phase
Retrieval" (`arXiv:2609.28198`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* Row-norm bounds & measurability: `haarRowNormMean_le_spectralNorm`,
  `integral_haarRowNorm_sq_le_spectralNorm_sq`, `one_le_haarRowNormMean_of_posSemidef`,
  `one_le_spectralNorm_of_posSemidef`, `measurable_haarRowNormMean`,
  `measurable_inverseTailProb_uncurry`, `supInverseTailErr`, `supInverseTailErr_nonneg`,
  `abs_sub_le_supInverseTailErr`, `supInverseTailErr_le_of_forall`, `measurable_supInverseTailErr`.
* Inverse-tail & threshold-shift results: `specialized_inverse_tail_deterministic`,
  `specialized_inverse_tail_quantitative`, `uniform_specialized_inverse_tail`,
  `inverse_tail_threshold_shift_quantitative`, `inverse_tail_threshold_shift`,
  `random_threshold_inverse_tail`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2609_28198

private abbrev SqMat (s : ℕ) := Matrix (Fin s) (Fin s) ℝ
private abbrev Orth (s : ℕ) := Matrix.orthogonalGroup (Fin s) ℝ
private abbrev SVDSpace (s : ℕ) := Orth s × Orth s × SqMat s

/-! ### 1. Haar-Sphere Row-Norm Bounds, Joint Measurability, and `supInverseTailErr` -/

section BasicBoundsAndMeasurability

private lemma orth_transpose_mul_self {s : ℕ} (Q : Orth s) :
    (Q : SqMat s)ᵀ * (Q : SqMat s) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp Q.2

private lemma orth_mul_transpose_self {s : ℕ} (Q : Orth s) :
    (Q : SqMat s) * (Q : SqMat s)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp Q.2

private lemma orth_isOrthonormalCols {s : ℕ} (Q : Orth s) : (Q : SqMat s).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (orth_transpose_mul_self Q)

private lemma orth_transpose_isOrthonormalCols {s : ℕ} (Q : Orth s) :
    (Q : SqMat s)ᵀ.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (by simpa using orth_mul_transpose_self Q)

private lemma gammaCoeff_sq_le (s : ℕ) : gammaCoeff s ^ 2 ≤ (s : ℝ) :=
  (pow_le_pow_left₀ (gammaCoeff_nonneg s) (gammaCoeff_le_sqrt s) 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg s))

private lemma norm_orth_mulVec_single {s : ℕ} (Q : Orth s) (k : Fin s) :
    ‖WithLp.toLp 2 ((Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1)‖ = 1 := by
  change ‖(Q : SqMat s).toEuclideanLin (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k 1))‖ = 1
  rw [(orth_isOrthonormalCols Q).norm_toEuclideanLin]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]; simp [Pi.single_apply]

private lemma ae_norm_haarSphereMeasure_eq_one {s : ℕ} (hs : 0 < s) :
    ∀ᵐ u ∂(haarSphereMeasure s), ‖WithLp.toLp 2 u‖ = 1 := by
  rw [haarSphereMeasure_eq_map_of_pos hs]
  have hcont : Continuous (fun Q : Orth s ↦
      (Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1) := continuous_pi fun i ↦ by
    have hcol : (fun Q : Orth s ↦ ((Q : SqMat s) *ᵥ Pi.single (M := fun _ ↦ ℝ) ⟨0, hs⟩ 1) i) =
        fun Q : Orth s ↦ (Q : SqMat s) i ⟨0, hs⟩ := by
      ext Q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    exact (continuous_apply (⟨0, hs⟩ : Fin s)).comp
      ((continuous_apply i).comp continuous_subtype_val)
  have hmeas : MeasurableSet {u : Fin s → ℝ | ‖WithLp.toLp 2 u‖ = 1} :=
    measurableSet_eq_fun (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable
      measurable_const
  rw [ae_map_iff hcont.measurable.aemeasurable hmeas]
  exact Filter.Eventually.of_forall fun Q ↦ norm_orth_mulVec_single Q ⟨0, hs⟩

private lemma ae_norm_haarSphereMeasure_le_one (s : ℕ) :
    ∀ᵐ u ∂(haarSphereMeasure s), ‖WithLp.toLp 2 u‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Filter.Eventually.of_forall fun u ↦ by
      have : WithLp.toLp 2 u = 0 := Subsingleton.elim _ _; simp [this]
  · filter_upwards [ae_norm_haarSphereMeasure_eq_one hs] with u hu using hu.le

private lemma norm_transpose_mulVec_le {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) (u : Fin s → ℝ) :
    ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ≤ Matrix.spectralNorm K * ‖WithLp.toLp 2 u‖ := by
  have h := Matrix.norm_toEuclideanLin_le_spectralNorm Kᵀ (WithLp.toLp 2 u)
  rwa [Matrix.spectralNorm_transpose] at h

private lemma continuous_norm_transpose_mulVec {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    Continuous (fun u : Fin s → ℝ ↦ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖) :=
  continuous_norm.comp ((LinearMap.continuous_of_finiteDimensional Kᵀ.toEuclideanLin).comp
    (PiLp.continuous_toLp 2 _))

private lemma ae_norm_transpose_mulVec_le_spectralNorm {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    ∀ᵐ u ∂(haarSphereMeasure s), ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ≤ Matrix.spectralNorm K := by
  filter_upwards [ae_norm_haarSphereMeasure_le_one s] with u hu
  exact (norm_transpose_mulVec_le K u).trans
    ((mul_le_mul_of_nonneg_left hu (Matrix.spectralNorm_nonneg K)).trans_eq (mul_one _))

private lemma integrable_norm_transpose_mulVec {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    Integrable (fun u : Fin s → ℝ ↦ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖) (haarSphereMeasure s) :=
  Integrable.mono' (integrable_const (Matrix.spectralNorm K))
    (continuous_norm_transpose_mulVec K).aestronglyMeasurable
    ((ae_norm_transpose_mulVec_le_spectralNorm K).mono fun _ h ↦ by
      rwa [Real.norm_of_nonneg (norm_nonneg _)])

private lemma integrable_norm_transpose_mulVec_sq {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    Integrable (fun u : Fin s → ℝ ↦ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2) (haarSphereMeasure s) :=
  Integrable.mono' (integrable_const (Matrix.spectralNorm K ^ 2))
    ((continuous_norm_transpose_mulVec K).pow 2).aestronglyMeasurable
    ((ae_norm_transpose_mulVec_le_spectralNorm K).mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- Upper bound `a_s(K) ≤ ‖K‖` for every `K ∈ ℝ^{s × n}`. -/
theorem haarRowNormMean_le_spectralNorm {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    haarRowNormMean K ≤ Matrix.spectralNorm K := by
  rw [haarRowNormMean_def]
  exact (integral_mono_ae (integrable_norm_transpose_mulVec K)
    (integrable_const (Matrix.spectralNorm K))
    (ae_norm_transpose_mulVec_le_spectralNorm K)).trans_eq (by simp)

/-- Second-moment upper bound `E_u ‖uᵀ K‖_2^2 ≤ ‖K‖^2` for every `K ∈ ℝ^{s × n}`. -/
theorem integral_haarRowNorm_sq_le_spectralNorm_sq {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ) :
    ∫ u, ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2 ∂(haarSphereMeasure s) ≤ Matrix.spectralNorm K ^ 2 :=
  (integral_mono_ae (integrable_norm_transpose_mulVec_sq K)
    (integrable_const (Matrix.spectralNorm K ^ 2))
    ((ae_norm_transpose_mulVec_le_spectralNorm K).mono fun _ h ↦
      pow_le_pow_left₀ (norm_nonneg _) h 2)).trans_eq (by simp)

/-- If `K Kᵀ ⪰ I_s` and `1 ≤ s`, then `1 ≤ a_s(K)`. -/
theorem one_le_haarRowNormMean_of_posSemidef {s n : ℕ} (hs : 1 ≤ s)
    {K : Matrix (Fin s) (Fin n) ℝ} (hK : (K * Kᵀ - 1).PosSemidef) :
    1 ≤ haarRowNormMean K := by
  rw [haarRowNormMean_def]
  have hle : ∫ _u, (1 : ℝ) ∂(haarSphereMeasure s) ≤
      ∫ u, ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ∂(haarSphereMeasure s) := by
    refine integral_mono_ae (integrable_const 1) (integrable_norm_transpose_mulVec K) ?_
    filter_upwards [ae_norm_haarSphereMeasure_eq_one (by omega : 0 < s)] with u hu
    have hq := hK.dotProduct_mulVec_nonneg u
    have h1 : star u ⬝ᵥ ((K * Kᵀ - 1) *ᵥ u) =
        ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2 - ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have hA : star u ⬝ᵥ ((K * Kᵀ) *ᵥ u) = ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          show star u ᵥ* K = Kᵀ *ᵥ u by ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct,
            mul_comm]]
        simp [dotProduct, sq]
      rw [hA, show star u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]]
    rw [h1, hu, one_pow] at hq; nlinarith [norm_nonneg (WithLp.toLp 2 (Kᵀ *ᵥ u))]
  simpa using hle

/-- If `K Kᵀ ⪰ I_s` and `1 ≤ s`, then `1 ≤ ‖K‖`. -/
theorem one_le_spectralNorm_of_posSemidef {s n : ℕ} (hs : 1 ≤ s)
    {K : Matrix (Fin s) (Fin n) ℝ} (hK : (K * Kᵀ - 1).PosSemidef) :
    1 ≤ Matrix.spectralNorm K :=
  (one_le_haarRowNormMean_of_posSemidef hs hK).trans (haarRowNormMean_le_spectralNorm K)

/-- `haarRowNormMean` is Borel measurable on `Matrix (Fin s) (Fin n) ℝ`. -/
theorem measurable_haarRowNormMean (s n : ℕ) :
    Measurable (fun K : Matrix (Fin s) (Fin n) ℝ ↦ haarRowNormMean K) := by
  have hcont : Continuous (fun K : Fin s → Fin n → ℝ ↦ haarRowNormMean (Matrix.of K)) := by
    rw [Metric.continuous_iff]; intro K ε hε
    have hspec : Continuous (fun A : Fin s → Fin n → ℝ ↦ Matrix.spectralNorm (Matrix.of A)) :=
      continuous_spectralNorm
    rcases Metric.continuous_iff.mp hspec 0 ε hε with ⟨δ, hδ, hδspec⟩
    refine ⟨δ, hδ, fun A hA ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : |haarRowNormMean (Matrix.of A) - haarRowNormMean (Matrix.of K)| ≤
        Matrix.spectralNorm (Matrix.of (A - K)) := by
      rw [haarRowNormMean_def, haarRowNormMean_def,
        ← integral_sub (integrable_norm_transpose_mulVec _) (integrable_norm_transpose_mulVec _)]
      calc _ ≤ ∫ u, |‖WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u)‖ -
                ‖WithLp.toLp 2 ((Matrix.of K)ᵀ *ᵥ u)‖| ∂(haarSphereMeasure s) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u, ‖WithLp.toLp 2 ((Matrix.of (A - K))ᵀ *ᵥ u)‖ ∂(haarSphereMeasure s) := by
            refine integral_mono_ae
              ((integrable_norm_transpose_mulVec _).sub (integrable_norm_transpose_mulVec _)).abs
              (integrable_norm_transpose_mulVec _) (Filter.Eventually.of_forall fun u ↦ ?_)
            have hsub : WithLp.toLp 2 ((Matrix.of (A - K))ᵀ *ᵥ u) =
                WithLp.toLp 2 ((Matrix.of A)ᵀ *ᵥ u) - WithLp.toLp 2 ((Matrix.of K)ᵀ *ᵥ u) := by
              ext i; simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
            dsimp only; rw [hsub]; exact abs_norm_sub_norm_le _ _
        _ = haarRowNormMean (Matrix.of (A - K)) := (haarRowNormMean_def _).symm
        _ ≤ Matrix.spectralNorm (Matrix.of (A - K)) := haarRowNormMean_le_spectralNorm _
    have hlt := hδspec (A - K) (by simpa [dist_eq_norm] using hA)
    simp only [show Matrix.of (0 : Fin s → Fin n → ℝ) = 0 from rfl, Matrix.spectralNorm_zero,
      Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.spectralNorm_nonneg _)] at hlt
    exact hdiff.trans_lt hlt
  exact hcont.measurable

private lemma measurable_matrix_det (s : ℕ) : Measurable (fun X : SqMat s ↦ X.det) := by
  have h : (fun X : SqMat s ↦ X.det) =
      fun X ↦ ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, X (σ k) k := by
    ext X; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul
    (Finset.measurable_prod _ fun k _ ↦ Matrix.measurable_apply (i := σ k) (j := k))

private lemma measurable_matrix_inv (s : ℕ) : Measurable (fun X : SqMat s ↦ X⁻¹) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have h : (fun X : SqMat s ↦ X⁻¹ i j) =
      fun X ↦ (X.det)⁻¹ * (X.updateRow j (Pi.single i 1)).det := by
    ext X; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [h]
  refine (measurable_matrix_det s).inv.mul ((measurable_matrix_det s).comp
    (Matrix.measurable_iff.mpr fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne ha] using (Matrix.measurable_apply (i := a) (j := b))

private lemma measurable_matrix_mul (s n : ℕ) :
    Measurable (fun p : SqMat s × Matrix (Fin s) (Fin n) ℝ ↦ p.1 * p.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have : (fun p : SqMat s × Matrix (Fin s) (Fin n) ℝ ↦ (p.1 * p.2) i j) =
      fun p ↦ ∑ k : Fin s, p.1 i k * p.2 k j := by ext p; simp [Matrix.mul_apply]
  rw [this]
  exact Finset.measurable_sum _ fun k _ ↦
    ((Matrix.measurable_apply (i := i) (j := k)).comp measurable_fst).mul
      ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_snd)

/-- Joint measurability of `(K, r) ↦ inverseTailProb K r`. -/
theorem measurable_inverseTailProb_uncurry (s n : ℕ) :
    Measurable (fun p : Matrix (Fin s) (Fin n) ℝ × ℝ ↦ inverseTailProb p.1 p.2) := by
  have hfun : (fun p : Matrix (Fin s) (Fin n) ℝ × ℝ ↦ inverseTailProb p.1 p.2) =
      fun p ↦ if p.2 ≤ 0 then 1
        else (stdGaussianMatrix s s).real {X | p.2 ≤ Matrix.spectralNorm (X⁻¹ * p.1)} := by
    ext p; exact inverseTailProb_def p.1 p.2
  rw [hfun]
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const ?_
  have hset : MeasurableSet
      {q : (Matrix (Fin s) (Fin n) ℝ × ℝ) × SqMat s |
        q.1.2 ≤ Matrix.spectralNorm (q.2⁻¹ * q.1.1)} :=
    measurableSet_le (measurable_snd.comp measurable_fst)
      (continuous_spectralNorm.measurable.comp ((measurable_matrix_mul s n).comp
        (((measurable_matrix_inv s).comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))))
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset)

/-- Uniform inverse-tail error
`sup_{r ∈ [R/2, 2R]} |Ψ_s(K; r) - (γ_s / r) a_s(K)|`. -/
noncomputable def supInverseTailErr {s n : ℕ} (R : ℝ) (K : Matrix (Fin s) (Fin n) ℝ) : ℝ :=
  sSup ((fun r ↦ |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K|) ''
    Set.Icc (R / 2) (2 * R))

/-- Definitional expansion of `supInverseTailErr`. -/
theorem supInverseTailErr_def {s n : ℕ} (R : ℝ) (K : Matrix (Fin s) (Fin n) ℝ) :
    supInverseTailErr R K =
      sSup ((fun r ↦ |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K|) ''
        Set.Icc (R / 2) (2 * R)) := by rfl

private lemma abs_err_le_global {s n : ℕ} {R r : ℝ} (hR : 0 < R)
    (hr : r ∈ Set.Icc (R / 2) (2 * R)) (K : Matrix (Fin s) (Fin n) ℝ) :
    |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K| ≤
      1 + 2 * gammaCoeff s / R * Matrix.spectralNorm K := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have h1 : |inverseTailProb K r| ≤ 1 :=
    (abs_of_nonneg (inverseTailProb_nonneg K r)).trans_le (inverseTailProb_le_one K r)
  have h2 : |gammaCoeff s / r * haarRowNormMean K| ≤
      2 * gammaCoeff s / R * Matrix.spectralNorm K := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (gammaCoeff_nonneg s) hrpos.le)
      (haarRowNormMean_nonneg K))]
    have hdiv : gammaCoeff s / r ≤ 2 * gammaCoeff s / R := by
      rw [div_le_div_iff₀ hrpos hR]; nlinarith [hr.1, gammaCoeff_nonneg s]
    exact mul_le_mul hdiv (haarRowNormMean_le_spectralNorm K) (haarRowNormMean_nonneg K)
      (div_nonneg (mul_nonneg two_pos.le (gammaCoeff_nonneg s)) hR.le)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma bddAbove_inverseTailErr_image {s n : ℕ} {R : ℝ} (hR : 0 < R)
    (K : Matrix (Fin s) (Fin n) ℝ) :
    BddAbove ((fun r ↦ |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K|) ''
      Set.Icc (R / 2) (2 * R)) :=
  ⟨1 + 2 * gammaCoeff s / R * Matrix.spectralNorm K,
    fun _ ⟨_, hr, hy⟩ ↦ hy ▸ abs_err_le_global hR hr K⟩

/-- `supInverseTailErr R K` is always nonnegative. -/
theorem supInverseTailErr_nonneg {s n : ℕ} (R : ℝ) (K : Matrix (Fin s) (Fin n) ℝ) :
    0 ≤ supInverseTailErr R K := by
  rw [supInverseTailErr_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Pointwise domination by `supInverseTailErr R K` for any `r ∈ [R / 2, 2 * R]` (`0 < R`). -/
theorem abs_sub_le_supInverseTailErr {s n : ℕ} {R r : ℝ} (hR : 0 < R)
    (hr : r ∈ Set.Icc (R / 2) (2 * R)) (K : Matrix (Fin s) (Fin n) ℝ) :
    |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K| ≤ supInverseTailErr R K := by
  rw [supInverseTailErr_def]
  exact le_csSup (bddAbove_inverseTailErr_image hR K) ⟨r, hr, rfl⟩

/-- Upper-bound introduction rule for `supInverseTailErr R K` (`0 < R`). -/
theorem supInverseTailErr_le_of_forall {s n : ℕ} {R B : ℝ} (hR : 0 < R)
    (K : Matrix (Fin s) (Fin n) ℝ)
    (hB : ∀ r ∈ Set.Icc (R / 2) (2 * R),
      |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K| ≤ B) :
    supInverseTailErr R K ≤ B := by
  rw [supInverseTailErr_def]
  exact csSup_le ⟨_, R, ⟨by linarith, by linarith⟩, rfl⟩ fun _ ⟨r, hr, hy⟩ ↦ hy ▸ hB r hr

private lemma supInverseTailErr_sq_le_global {s n : ℕ} {R : ℝ} (hR : 0 < R)
    (K : Matrix (Fin s) (Fin n) ℝ) :
    (supInverseTailErr R K) ^ 2 ≤ 2 + 8 * (s : ℝ) / R ^ 2 * Matrix.spectralNorm K ^ 2 := by
  have hglob : supInverseTailErr R K ≤ 1 + 2 * gammaCoeff s / R * Matrix.spectralNorm K :=
    supInverseTailErr_le_of_forall hR K fun _ hr ↦ abs_err_le_global hR hr K
  have hsq := pow_le_pow_left₀ (supInverseTailErr_nonneg R K) hglob 2
  set b : ℝ := 2 * gammaCoeff s / R * Matrix.spectralNorm K
  have h2 : (1 + b) ^ 2 ≤ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (1 - b)]
  have hb : 2 * b ^ 2 = 8 * gammaCoeff s ^ 2 / R ^ 2 * Matrix.spectralNorm K ^ 2 := by
    simp only [b]; ring
  have hγ8 : 8 * gammaCoeff s ^ 2 ≤ 8 * (s : ℝ) := by linarith [gammaCoeff_sq_le s]
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ8 (sq_nonneg R))
    (sq_nonneg (Matrix.spectralNorm K))
  linarith

private lemma tendsto_inverseTailProb_of_monotone_tendsto {s n : ℕ} (K : Matrix (Fin s) (Fin n) ℝ)
    {r : ℝ} (hr : 0 < r) {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) (hq_mono : Monotone q)
    (hq_lim : Filter.Tendsto q Filter.atTop (nhds r)) :
    Filter.Tendsto (fun k ↦ inverseTailProb K (q k)) Filter.atTop (nhds (inverseTailProb K r)) := by
  have hrew : (fun k ↦ inverseTailProb K (q k)) =
      fun k ↦ ((stdGaussianMatrix s s) {X | q k ≤ Matrix.spectralNorm (X⁻¹ * K)}).toReal := by
    ext k; rw [inverseTailProb_of_pos K (hq_pos k), Measure.real_def]
  rw [hrew, inverseTailProb_of_pos K hr, Measure.real_def]
  have hinter : (⋂ k, {X : SqMat s | q k ≤ Matrix.spectralNorm (X⁻¹ * K)}) =
      {X : SqMat s | r ≤ Matrix.spectralNorm (X⁻¹ * K)} := by
    ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ le_of_tendsto hq_lim (Filter.Eventually.of_forall h),
      fun h k ↦ (hq_mono.ge_of_tendsto hq_lim k).trans h⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (hinter ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (measurableSet_le measurable_const (continuous_spectralNorm.measurable.comp
        ((measurable_matrix_mul s n).comp
          ((measurable_matrix_inv s).prodMk measurable_const)))).nullMeasurableSet)
      (fun _ _ hab _ hX ↦ (hq_mono hab).trans hX) ⟨0, measure_ne_top _ _⟩)

/-- `supInverseTailErr R` is Borel measurable on `Matrix (Fin s) (Fin n) ℝ` for every `R > 0`. -/
theorem measurable_supInverseTailErr (s n : ℕ) {R : ℝ} (hR : 0 < R) :
    Measurable (fun K : Matrix (Fin s) (Fin n) ℝ ↦ supInverseTailErr R K) := by
  let S : Set ℝ := {r ∈ Set.Icc (R / 2) (2 * R) | r = R / 2 ∨ ∃ q : ℚ, (q : ℝ) = r}
  have hS_sub : S ⊆ Set.Icc (R / 2) (2 * R) := fun _ hr ↦ hr.1
  have : Countable S :=
    (((Set.countable_singleton (R / 2)).union (Set.countable_range (fun q : ℚ ↦ (q : ℝ)))).mono
      (by rintro r ⟨_, rfl | ⟨q, rfl⟩⟩; exacts [Or.inl rfl, Or.inr ⟨q, rfl⟩])).to_subtype
  let f : Matrix (Fin s) (Fin n) ℝ → ℝ → ℝ :=
    fun K r ↦ |inverseTailProb K r - gammaCoeff s / r * haarRowNormMean K|
  have heq : (fun K : Matrix (Fin s) (Fin n) ℝ ↦ supInverseTailErr R K) =
      fun K ↦ (⨆ x : S, ENNReal.ofReal (f K x.1)).toReal := by
    ext K
    obtain ⟨M, hM⟩ := bddAbove_inverseTailErr_image hR K
    have hsup_ne_top : (⨆ x : S, ENNReal.ofReal (f K x.1)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hM ⟨x.1, hS_sub x.2, rfl⟩))
    have hle_sup : ∀ r ∈ S, f K r ≤ (⨆ x : S, ENNReal.ofReal (f K x.1)).toReal := fun r hr ↦ by
      have hfnn : 0 ≤ f K r := abs_nonneg _
      rw [← ENNReal.toReal_ofReal hfnn]
      exact ENNReal.toReal_mono hsup_ne_top (le_iSup (fun x : S ↦ ENNReal.ofReal (f K x.1)) ⟨r, hr⟩)
    refine le_antisymm (supInverseTailErr_le_of_forall hR K fun r hr ↦ ?_)
      (ENNReal.toReal_le_of_le_ofReal (supInverseTailErr_nonneg R K)
        (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (abs_sub_le_supInverseTailErr hR (hS_sub x.2) K)))
    by_cases hreq : r = R / 2
    · exact hle_sup r ⟨hr, Or.inl hreq⟩
    · have hlt : R / 2 < r := lt_of_le_of_ne hr.1 (Ne.symm hreq)
      have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      choose q₀ hq₀ using fun k : ℕ ↦ exists_rat_btwn
        (max_lt hlt (sub_lt_self r (div_pos (sub_pos.mpr hlt) (by positivity : (0 : ℝ) < k + 2))))
      let q : ℕ → ℚ := fun k ↦ (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one q₀
      have hq_ge : ∀ k, (q₀ k : ℝ) ≤ (q k : ℝ) := fun k ↦ by
        exact_mod_cast Finset.le_sup' q₀ (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hq_lt : ∀ k, (q k : ℝ) < r := fun k ↦ by
        rw [Finset.apply_sup'_eq_sup'_comp Finset.nonempty_range_add_one Rat.cast Rat.cast_max,
          Finset.sup'_lt_iff]
        exact fun j _ ↦ (hq₀ j).2
      have hq_mono : Monotone (fun k ↦ (q k : ℝ)) := fun a b hab ↦ by
        change (q a : ℝ) ≤ (q b : ℝ)
        exact_mod_cast Finset.sup'_mono q₀ (Finset.range_mono (Nat.add_le_add_right hab 1))
          Finset.nonempty_range_add_one
      have hq_lo : ∀ k, R / 2 ≤ (q k : ℝ) := fun k ↦
        (le_max_left _ _).trans ((hq₀ k).1.le.trans (hq_ge k))
      have hq_lim : Filter.Tendsto (fun k ↦ (q k : ℝ)) Filter.atTop (nhds r) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun k : ℕ ↦ r - (r - R / 2) / ((k : ℝ) + 2)) (h := fun _ ↦ r)
          (by simpa using tendsto_const_nhds.sub (((tendsto_const_div_atTop_nhds_zero_nat
            (r - R / 2)).comp (Filter.tendsto_add_atTop_nat 2)).congr fun k ↦ by simp))
          tendsto_const_nhds
          (Filter.Eventually.of_forall fun k ↦
            (le_max_right _ _).trans ((hq₀ k).1.le.trans (hq_ge k)))
          (Filter.Eventually.of_forall fun k ↦ (hq_lt k).le)
      have hf_lim : Filter.Tendsto (fun k ↦ f K (q k : ℝ)) Filter.atTop (nhds (f K r)) :=
        ((tendsto_inverseTailProb_of_monotone_tendsto K hrpos
          (fun k ↦ lt_of_lt_of_le (by positivity) (hq_lo k)) hq_mono hq_lim).sub
          ((tendsto_const_nhds.div hq_lim hrpos.ne').mul tendsto_const_nhds)).abs
      exact le_of_tendsto hf_lim (Filter.Eventually.of_forall fun k ↦
        hle_sup (q k : ℝ) ⟨⟨hq_lo k, (hq_lt k).le.trans hr.2⟩, Or.inr ⟨q k, rfl⟩⟩)
  rw [heq]
  exact ENNReal.measurable_toReal.comp (Measurable.iSup fun x ↦
    (continuous_abs.measurable.comp (((measurable_inverseTailProb_uncurry s n).comp
      (measurable_id.prodMk measurable_const)).sub
      (measurable_const.mul (measurable_haarRowNormMean s n)))).ennreal_ofReal)

end BasicBoundsAndMeasurability

/-! ### 2. Deterministic SVD Sandwich and Hard-Edge Pointwise Bound -/

section DeterministicSVDAndPointwiseBound

private lemma svd_inv_eq {s : ℕ} (U V : Orth s) (σ : Fin s → ℝ) (hσ : ∀ i, 0 < σ i) :
    ((U : SqMat s) * Matrix.diagonal σ * (V : SqMat s)ᵀ)⁻¹ =
      (V : SqMat s) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (U : SqMat s)ᵀ := by
  have hdiag : Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [(hσ i).ne']
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  refine Matrix.inv_eq_right_inv ?_
  calc ((U : SqMat s) * Matrix.diagonal σ * (V : SqMat s)ᵀ) *
        ((V : SqMat s) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (U : SqMat s)ᵀ)
      = (U : SqMat s) * Matrix.diagonal σ * ((V : SqMat s)ᵀ * (V : SqMat s)) *
          Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (U : SqMat s)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (U : SqMat s) * (Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *
          (U : SqMat s)ᵀ := by
        rw [orth_transpose_mul_self V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, orth_mul_transpose_self U]

private lemma svd_spectralNorm_bounds {m n : ℕ} (hm : 1 ≤ m) (U V : Orth (m + 1))
    (σ : Fin (m + 1) → ℝ) (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ)
    (K : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    let X : SqMat (m + 1) := (U : SqMat (m + 1)) * Matrix.diagonal σ * (V : SqMat (m + 1))ᵀ
    let u₁ : Fin (m + 1) → ℝ := (U : SqMat (m + 1)) *ᵥ Pi.single (M := fun _ ↦ ℝ) (Fin.last m) 1
    let ρ₁ : ℝ := σ (Fin.last m)
    let ρ₂ : ℝ := σ ⟨m - 1, by omega⟩
    ρ₁⁻¹ * ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁)‖ ≤ Matrix.spectralNorm (X⁻¹ * K) ∧
    Matrix.spectralNorm (X⁻¹ * K) ≤
      ρ₁⁻¹ * ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁)‖ + ρ₂⁻¹ * Matrix.spectralNorm K := by
  intro X u₁ ρ₁ ρ₂
  let M : Matrix (Fin (m + 1)) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ (σ i)⁻¹) * ((U : SqMat (m + 1))ᵀ * K)
  have hXinv : Matrix.spectralNorm (X⁻¹ * K) = Matrix.spectralNorm M := by
    rw [svd_inv_eq U V σ hσ_pos, show ((V : SqMat (m + 1)) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
      (U : SqMat (m + 1))ᵀ) * K = (V : SqMat (m + 1)) * M by simp only [M, Matrix.mul_assoc]]
    exact (orth_isOrthonormalCols V).spectralNorm_mul_left M
  rw [hXinv]
  have hrow_last : ∀ j : Fin n, ((U : SqMat (m + 1))ᵀ * K) (Fin.last m) j = (Kᵀ *ᵥ u₁) j := by
    intro j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, u₁]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∑ l : Fin (m + 1), (U : SqMat (m + 1)) k l *
      Pi.single (M := fun _ ↦ ℝ) (Fin.last m) (1 : ℝ) l =
      (U : SqMat (m + 1)) k (Fin.last m) by simp [Pi.single_apply], mul_comm]
  have hM_last : ∀ x : EuclideanSpace ℝ (Fin n),
      (M.toEuclideanLin x) (Fin.last m) = ρ₁⁻¹ * ((Kᵀ *ᵥ u₁) ⬝ᵥ x.ofLp) := fun x ↦ by
    change (M *ᵥ x.ofLp) (Fin.last m) = _
    simp only [M, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow_last j, mul_assoc]; rfl
  constructor
  · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Kᵀ *ᵥ u₁)
    by_cases hv : v = 0
    · simp only [v] at hv; rw [hv, norm_zero, mul_zero]; exact Matrix.spectralNorm_nonneg M
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcoord : |(M.toEuclideanLin v) (Fin.last m)| ≤ Matrix.spectralNorm M * ‖v‖ :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M.toEuclideanLin v) (Fin.last m) :
          |(M.toEuclideanLin v) (Fin.last m)| ≤ ‖M.toEuclideanLin v‖).trans
          (Matrix.norm_toEuclideanLin_le_spectralNorm M v)
      have hval : (M.toEuclideanLin v) (Fin.last m) = ρ₁⁻¹ * ‖v‖ ^ 2 := by
        rw [hM_last v, EuclideanSpace.norm_sq_eq]; congr 1; simp [v, dotProduct, sq]
      have hρ₁_pos : 0 < ρ₁ := hσ_pos (Fin.last m)
      rw [hval, abs_of_nonneg (by positivity)] at hcoord; nlinarith
  · let M₁ : Matrix (Fin (m + 1)) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i = Fin.last m then M i j else 0
    let M₂ : Matrix (Fin (m + 1)) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i = Fin.last m then 0 else M i j
    have hsplit : M = M₁ + M₂ := by ext i j; by_cases hi : i = Fin.last m <;> simp [M₁, M₂, hi]
    have hM₁ : Matrix.spectralNorm M₁ ≤ ρ₁⁻¹ * ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁)‖ := by
      have hρ₁_nn : 0 ≤ ρ₁⁻¹ := inv_nonneg.mpr (hσ_pos (Fin.last m)).le
      rw [Matrix.spectralNorm_le_iff (mul_nonneg hρ₁_nn (norm_nonneg _))]; intro x
      have hnorm : ‖M₁.toEuclideanLin x‖ = |(M.toEuclideanLin x) (Fin.last m)| := by
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, sq_abs]
        have hterm : ∀ i : Fin (m + 1), ‖(M₁.toEuclideanLin x) i‖ ^ 2 =
            if i = Fin.last m then ((M.toEuclideanLin x) (Fin.last m)) ^ 2 else 0 := fun i ↦ by
          by_cases hi : i = Fin.last m
          · subst hi
            have hci : (M₁.toEuclideanLin x) (Fin.last m) = (M.toEuclideanLin x) (Fin.last m) := by
              change (M₁ *ᵥ x.ofLp) (Fin.last m) = (M *ᵥ x.ofLp) (Fin.last m)
              simp [M₁, Matrix.mulVec, dotProduct]
            rw [hci, Real.norm_eq_abs, sq_abs]; simp
          · have hci : (M₁.toEuclideanLin x) i = 0 := by
              change (M₁ *ᵥ x.ofLp) i = 0; simp [M₁, hi, Matrix.mulVec, dotProduct]
            rw [hci, norm_zero, zero_pow two_ne_zero]; simp [hi]
        simp_rw [hterm]; simp
      rw [hnorm, hM_last x, abs_mul, abs_of_nonneg hρ₁_nn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ₁_nn
      rw [show (Kᵀ *ᵥ u₁) ⬝ᵥ x.ofLp = ⟪WithLp.toLp 2 (Kᵀ *ᵥ u₁), x⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]]
      exact abs_real_inner_le_norm _ _
    have hM₂ : Matrix.spectralNorm M₂ ≤ ρ₂⁻¹ * Matrix.spectralNorm K := by
      have hρ₂_pos : 0 < ρ₂ := hσ_pos ⟨m - 1, by omega⟩
      have hK_nn := Matrix.spectralNorm_nonneg K
      rw [Matrix.spectralNorm_le_iff (mul_nonneg (inv_nonneg.mpr hρ₂_pos.le) hK_nn)]; intro x
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin (m + 1), ‖(M₂.toEuclideanLin x) i‖ ^ 2 ≤
          ρ₂⁻¹ ^ 2 * ‖((U : SqMat (m + 1))ᵀ * K).toEuclideanLin x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = Fin.last m
        · have hci : (M₂.toEuclideanLin x) i = 0 := by
            change (M₂ *ᵥ x.ofLp) i = 0; simp [M₂, hi, Matrix.mulVec, dotProduct]
          rw [hci, norm_zero, zero_pow two_ne_zero]; positivity
        · have hinv : (σ i)⁻¹ ≤ ρ₂⁻¹ := inv_anti₀ hρ₂_pos (hσ_anti (Fin.mk_le_mk.mpr
            (by have : i.val ≠ m := fun h ↦ hi (Fin.ext h); omega)))
          have hci : (M₂.toEuclideanLin x) i =
              (σ i)⁻¹ * (((U : SqMat (m + 1))ᵀ * K).toEuclideanLin x) i := by
            change (M₂ *ᵥ x.ofLp) i = (σ i)⁻¹ * (((U : SqMat (m + 1))ᵀ * K) *ᵥ x.ofLp) i
            simp only [M₂, M, hi, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Matrix.diagonal_mul]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hci, norm_mul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos i).le)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr (hσ_pos i).le) hinv 2) (sq_nonneg _)
      have hnormU : ‖((U : SqMat (m + 1))ᵀ * K).toEuclideanLin x‖ = ‖K.toEuclideanLin x‖ := by
        rw [show ((U : SqMat (m + 1))ᵀ * K).toEuclideanLin x =
            (U : SqMat (m + 1))ᵀ.toEuclideanLin (K.toEuclideanLin x) by
          ext i; change (((U : SqMat (m + 1))ᵀ * K) *ᵥ x.ofLp) i =
            ((U : SqMat (m + 1))ᵀ *ᵥ (K *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]]
        exact (orth_transpose_isOrthonormalCols U).norm_toEuclideanLin _
      rw [hnormU] at hsum_le
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_toEuclideanLin_le_spectralNorm K x) 2) (sq_nonneg _)).trans_eq (by ring))
    exact (hsplit ▸ Matrix.spectralNorm_add_le M₁ M₂).trans (add_le_add hM₁ hM₂)

private lemma integrable_sigmaMin_le_rowNorm {m n : ℕ} (K : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (c : ℝ) :
    Integrable (fun u : Fin (m + 1) → ℝ ↦
      (stdGaussianMatrix (m + 1) (m + 1)).real
        {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / c}) (haarSphereMeasure (m + 1)) := by
  have hset : MeasurableSet {p : (Fin (m + 1) → ℝ) × SqMat (m + 1) |
      sigmaMin p.2 ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ p.1)‖ / c} :=
    measurableSet_le (measurable_sigmaMin.comp measurable_snd)
      (((continuous_norm_transpose_mulVec K).measurable.comp measurable_fst).div_const c)
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma svd_fubini_prob {m n : ℕ} (K : Matrix (Fin (m + 1)) (Fin n) ℝ) (c : ℝ) :
    let P := (haarOrthogonalMeasure (m + 1)).prod
      ((haarOrthogonalMeasure (m + 1)).prod (stdGaussianMatrix (m + 1) (m + 1)))
    let u₁ : SVDSpace (m + 1) → (Fin (m + 1) → ℝ) := fun ω ↦
      ((ω.1 * svdLeft ω.2.2 : Orth (m + 1)) : SqMat (m + 1)) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (Fin.last m) 1
    let ρ₁ : SVDSpace (m + 1) → ℝ := fun ω ↦ decreasingSingularValues ω.2.2 (Fin.last m)
    P.real {ω | ρ₁ ω ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖ / c} =
      ∫ u, (stdGaussianMatrix (m + 1) (m + 1)).real
        {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / c} ∂(haarSphereMeasure (m + 1)) := by
  intro P u₁ ρ₁
  obtain ⟨_, _, _, hσ_law, _, _, _, _⟩ := exists_haar_svd_stdGaussianMatrix (m + 1)
  obtain ⟨hu_law, _, hu_indep, _⟩ := hasLaw_svd_col_and_indep_singularValues m
  have hρ₁_meas : Measurable (fun v : Fin (m + 1) → ℝ ↦ v (Fin.last m)) :=
    measurable_pi_apply (Fin.last m)
  have hρ₁_law : P.map ρ₁ = (stdGaussianMatrix (m + 1) (m + 1)).map sigmaMin := by
    change P.map ((fun v : Fin (m + 1) → ℝ ↦ v (Fin.last m)) ∘
      fun ω ↦ decreasingSingularValues ω.2.2) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hρ₁_meas.aemeasurable hσ_law.aemeasurable,
      hσ_law.map_eq, Measure.map_map hρ₁_meas (measurable_decreasingSingularValues (m + 1))]
    congr 1; ext G
    simp only [Function.comp_apply, decreasingSingularValues_apply,
      sigmaMin_eq_singularValue (Nat.succ_pos m), Fin.val_last]; rfl
  have hu_map : P.map u₁ = haarSphereMeasure (m + 1) := by
    rw [hu_law.map_eq, ← haarSphereMeasure_eq_map (m + 1)]
  have hprod : P.map (fun ω ↦ (u₁ ω, ρ₁ ω)) =
      (haarSphereMeasure (m + 1)).prod ((stdGaussianMatrix (m + 1) (m + 1)).map sigmaMin) := by
    rw [← hu_map, ← hρ₁_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hu_law.aemeasurable
      (hρ₁_meas.aemeasurable.comp_aemeasurable hσ_law.aemeasurable)).mp
      (hu_indep.comp measurable_id hρ₁_meas)
  let E : Set ((Fin (m + 1) → ℝ) × ℝ) := {p | p.2 ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ p.1)‖ / c}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_snd
    (((continuous_norm_transpose_mulVec K).measurable.comp measurable_fst).div_const c)
  have hpair_aem : AEMeasurable (fun ω ↦ (u₁ ω, ρ₁ ω)) P :=
    hu_law.aemeasurable.prodMk (hρ₁_meas.aemeasurable.comp_aemeasurable hσ_law.aemeasurable)
  have hmeas_eq : P {ω | ρ₁ ω ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖ / c} =
      ∫⁻ u, ((stdGaussianMatrix (m + 1) (m + 1)).map sigmaMin)
        (Set.Iic (‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / c)) ∂(haarSphereMeasure (m + 1)) := by
    change P ((fun ω ↦ (u₁ ω, ρ₁ ω)) ⁻¹' E) = _
    rw [← Measure.map_apply_of_aemeasurable hpair_aem hE_meas, hprod, Measure.prod_apply hE_meas]
    rfl
  rw [Measure.real_def, hmeas_eq]
  simp_rw [show ∀ u : Fin (m + 1) → ℝ, ((stdGaussianMatrix (m + 1) (m + 1)).map sigmaMin)
      (Set.Iic (‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / c)) =
      ENNReal.ofReal ((stdGaussianMatrix (m + 1) (m + 1)).real
        {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / c}) from fun u ↦ by
    rw [Measure.map_apply measurable_sigmaMin measurableSet_Iic, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sigmaMin_le_rowNorm K c)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma svd_rho2_tail_bound {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR_ge1 : 1 ≤ R) :
    let P := (haarOrthogonalMeasure (m + 1)).prod
      ((haarOrthogonalMeasure (m + 1)).prod (stdGaussianMatrix (m + 1) (m + 1)))
    P.real {ω | decreasingSingularValues ω.2.2 ⟨m - 1, by omega⟩ ≤ R ^ (-(17 : ℝ) / 20)} ≤
      (1 / 12 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20) := by
  intro P
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hpre : {ω : SVDSpace (m + 1) |
      decreasingSingularValues ω.2.2 ⟨m - 1, by omega⟩ ≤ R ^ (-(17 : ℝ) / 20)} =
      (Prod.snd ∘ Prod.snd) ⁻¹'
        {G : SqMat (m + 1) | orderedSingularValues G ⟨1, by omega⟩ ≤ R ^ (-(17 : ℝ) / 20)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
      decreasingSingularValues_apply, orderedSingularValues_apply,
      show m + 1 - 1 - 1 = m - 1 by omega]
  have hmp := (measurePreserving_snd (μ := haarOrthogonalMeasure (m + 1))
      (ν := stdGaussianMatrix (m + 1) (m + 1))).comp
    (measurePreserving_snd (μ := haarOrthogonalMeasure (m + 1))
      (ν := (haarOrthogonalMeasure (m + 1)).prod (stdGaussianMatrix (m + 1) (m + 1))))
  have hset_meas : MeasurableSet
      {G : SqMat (m + 1) | orderedSingularValues G ⟨1, by omega⟩ ≤ R ^ (-(17 : ℝ) / 20)} :=
    measurableSet_le ((measurable_pi_apply (⟨1, by omega⟩ : Fin (m + 1))).comp
      (measurable_orderedSingularValues (m + 1))) measurable_const
  rw [hpre, Measure.real_def, hmp.measure_preimage hset_meas.nullMeasurableSet, ← Measure.real_def]
  have hcut_le1 : R ^ (-(17 : ℝ) / 20) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num : (-(17 : ℝ) / 20) ≤ 0)
  refine (square_second_singular_value_r3 (by omega : 2 ≤ m + 1)
    (Real.rpow_nonneg hR_pos.le _) hcut_le1).trans_eq ?_
  rw [← Real.rpow_natCast (R ^ (-(17 : ℝ) / 20)) 3, ← Real.rpow_mul hR_pos.le]; norm_num

private lemma svd_pointwise_lower_upper {m n : ℕ} (hm : 1 ≤ m) {C₁ r₀ R r : ℝ}
    (hC₁ : 0 < C₁) (hR_pos : 0 < R) (hr : r ∈ Set.Icc (R / 2) (2 * R))
    (hRnegδ : R ^ (-(1 : ℝ) / 20) ≤ 1 / 2) (h2R : 2 * R ^ (-(19 : ℝ) / 20) ≤ r₀)
    (hexp : ∀ x : ℝ, 0 ≤ x → x ≤ r₀ →
      gammaCoeff (m + 1) * x - (stdGaussianMatrix (m + 1) (m + 1)).real {G | sigmaMin G ≤ x} ≤
        C₁ * ((m + 1 : ℕ) : ℝ) * x ^ 2)
    {K : Matrix (Fin (m + 1)) (Fin n) ℝ} (hK : Matrix.spectralNorm K ≤ R ^ ((1 : ℝ) / 20)) :
    (gammaCoeff (m + 1) / r) * haarRowNormMean K -
        4 * C₁ * ((m + 1 : ℕ) : ℝ) * R ^ (-(2 : ℝ)) * Matrix.spectralNorm K ^ 2 ≤
      inverseTailProb K r ∧
    inverseTailProb K r ≤
      (gammaCoeff (m + 1) / r) * haarRowNormMean K +
        (1 / 12 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20) +
        4 * gammaCoeff (m + 1) * R ^ (-(21 : ℝ) / 20) * Matrix.spectralNorm K := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have h1m_ge_half : (1 : ℝ) / 2 ≤ 1 - R ^ (-(1 : ℝ) / 20) := by linarith
  have h1m_pos : 0 < 1 - R ^ (-(1 : ℝ) / 20) := by linarith
  have hR_ge1 : 1 ≤ R := by
    by_contra hlt; push Not at hlt
    linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR_pos hlt.le
      (by norm_num : (-(1 : ℝ) / 20) ≤ 0)]
  let P := (haarOrthogonalMeasure (m + 1)).prod
    ((haarOrthogonalMeasure (m + 1)).prod (stdGaussianMatrix (m + 1) (m + 1)))
  let U : SVDSpace (m + 1) → Orth (m + 1) := fun ω ↦ ω.1 * svdLeft ω.2.2
  let V : SVDSpace (m + 1) → Orth (m + 1) := fun ω ↦ ω.2.1 * svdRight ω.2.2
  let σ : SVDSpace (m + 1) → (Fin (m + 1) → ℝ) := fun ω ↦ decreasingSingularValues ω.2.2
  let X : SVDSpace (m + 1) → SqMat (m + 1) :=
    fun ω ↦ (U ω : SqMat (m + 1)) * Matrix.diagonal (σ ω) * (V ω : SqMat (m + 1))ᵀ
  let u₁ : SVDSpace (m + 1) → (Fin (m + 1) → ℝ) :=
    fun ω ↦ (U ω : SqMat (m + 1)) *ᵥ Pi.single (M := fun _ ↦ ℝ) (Fin.last m) 1
  let ρ₁ : SVDSpace (m + 1) → ℝ := fun ω ↦ σ ω (Fin.last m)
  let ρ₂ : SVDSpace (m + 1) → ℝ := fun ω ↦ σ ω ⟨m - 1, by omega⟩
  obtain ⟨hX_law, _, _, _, _, _, _, _⟩ := exists_haar_svd_stdGaussianMatrix (m + 1)
  have hP_ae_sv : ∀ᵐ ω ∂P, (∀ k : Fin (m + 1), 0 < σ ω k) ∧ StrictAnti (σ ω) :=
    (((measurePreserving_snd (μ := haarOrthogonalMeasure (m + 1))
        (ν := stdGaussianMatrix (m + 1) (m + 1))).comp
      (measurePreserving_snd (μ := haarOrthogonalMeasure (m + 1))
        (ν := (haarOrthogonalMeasure (m + 1)).prod
          (stdGaussianMatrix (m + 1) (m + 1))))).quasiMeasurePreserving).ae
      (ae_strictAnti_decreasingSingularValues_stdGaussianMatrix (m + 1))
  have hΨ_eq : inverseTailProb K r = P.real {ω | r ≤ Matrix.spectralNorm ((X ω)⁻¹ * K)} := by
    have hset_m : MeasurableSet {G : SqMat (m + 1) | r ≤ Matrix.spectralNorm (G⁻¹ * K)} :=
      measurableSet_le measurable_const (continuous_spectralNorm.measurable.comp
        ((measurable_matrix_mul (m + 1) n).comp ((measurable_matrix_inv (m + 1)).prodMk
          measurable_const)))
    rw [inverseTailProb_of_pos K hrpos, Measure.real_def, Measure.real_def, ← hX_law.map_eq,
      Measure.map_apply_of_aemeasurable hX_law.aemeasurable hset_m]; rfl
  constructor
  · have hlower_sub : {ω | ρ₁ ω ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖ / r} ≤ᵐ[P]
        {ω | r ≤ Matrix.spectralNorm ((X ω)⁻¹ * K)} := by
      filter_upwards [hP_ae_sv] with ω ⟨hpos, hanti⟩ hle
      have hdet := (svd_spectralNorm_bounds hm (U ω) (V ω) (σ ω) hpos hanti.antitone K).1
      rw [le_div_iff₀ hrpos] at hle
      exact (by rw [inv_mul_eq_div, le_div_iff₀ (hpos (Fin.last m))]; linarith :
        r ≤ (ρ₁ ω)⁻¹ * ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖).trans hdet
    have hlower_prob : ∫ u, (stdGaussianMatrix (m + 1) (m + 1)).real
          {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / r} ∂(haarSphereMeasure (m + 1)) ≤
        inverseTailProb K r := by
      rw [← svd_fubini_prob K r, hΨ_eq, Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hlower_sub)
    have hpt : ∀ᵐ u ∂(haarSphereMeasure (m + 1)),
        (gammaCoeff (m + 1) / r) * ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ -
          (C₁ * ((m + 1 : ℕ) : ℝ) / r ^ 2) * ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2 ≤
        (stdGaussianMatrix (m + 1) (m + 1)).real
          {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / r} := by
      filter_upwards [ae_norm_haarSphereMeasure_le_one (m + 1)] with u hu
      set x : ℝ := ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / r
      have hx_le : x ≤ r₀ := by
        have hku : ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ≤ R ^ ((1 : ℝ) / 20) :=
          ((norm_transpose_mulVec_le K u).trans
            ((mul_le_mul_of_nonneg_left hu (Matrix.spectralNorm_nonneg K)).trans_eq
              (mul_one _))).trans hK
        have h2 : R ^ ((1 : ℝ) / 20) / (R / 2) = 2 * R ^ (-(19 : ℝ) / 20) := by
          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one R]
          rw [← Real.rpow_sub hR_pos]; congr 1; ring
        exact ((div_le_div₀ (Real.rpow_nonneg hR_pos.le _) hku (by positivity) hr.1).trans_eq
          h2).trans h2R
      have hhi := hexp x (div_nonneg (norm_nonneg _) hrpos.le) hx_le
      have halg : gammaCoeff (m + 1) * x - C₁ * ((m + 1 : ℕ) : ℝ) * x ^ 2 =
          (gammaCoeff (m + 1) / r) * ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ -
            (C₁ * ((m + 1 : ℕ) : ℝ) / r ^ 2) * ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ ^ 2 := by
        simp only [x]; ring
      linarith
    have hint_le := integral_mono_ae (((integrable_norm_transpose_mulVec K).const_mul _).sub
      ((integrable_norm_transpose_mulVec_sq K).const_mul _))
      (integrable_sigmaMin_le_rowNorm K r) hpt
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_sub ((integrable_norm_transpose_mulVec K).const_mul _)
        ((integrable_norm_transpose_mulVec_sq K).const_mul _),
      integral_const_mul, integral_const_mul, ← haarRowNormMean_def] at hint_le
    have hr2 : 1 / r ^ 2 ≤ 4 * R ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hR_pos.le, Real.rpow_two, ← div_eq_mul_inv,
        div_le_div_iff₀ (sq_pos_of_pos hrpos) (sq_pos_of_pos hR_pos)]; nlinarith [hr.1]
    have hcoeff : C₁ * ((m + 1 : ℕ) : ℝ) / r ^ 2 ≤ 4 * C₁ * ((m + 1 : ℕ) : ℝ) * R ^ (-(2 : ℝ)) := by
      rw [div_eq_mul_one_div]
      linarith [mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ C₁ * ((m + 1 : ℕ) : ℝ))]
    have hrem := mul_le_mul hcoeff (integral_haarRowNorm_sq_le_spectralNorm_sq K)
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    linarith [hint_le.trans hlower_prob]
  · have hupper_sub : {ω | r ≤ Matrix.spectralNorm ((X ω)⁻¹ * K)} ≤ᵐ[P]
        ({ω | ρ₂ ω ≤ R ^ (-(17 : ℝ) / 20)} ∪
          {ω | ρ₁ ω ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖ / (r * (1 - R ^ (-(1 : ℝ) / 20)))}) := by
      filter_upwards [hP_ae_sv] with ω ⟨hpos, hanti⟩ hge
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_cases hρ₂ : ρ₂ ω ≤ R ^ (-(17 : ℝ) / 20)
      · exact Or.inl hρ₂
      · right; push Not at hρ₂
        have hdet := (svd_spectralNorm_bounds hm (U ω) (V ω) (σ ω) hpos hanti.antitone K).2
        have hinv_ρ₂ : (ρ₂ ω)⁻¹ ≤ R ^ ((17 : ℝ) / 20) := by
          rw [inv_le_comm₀ (hpos ⟨m - 1, by omega⟩) (Real.rpow_pos_of_pos hR_pos _),
            ← Real.rpow_neg hR_pos.le]
          exact hρ₂.le.trans_eq' (by congr 1; ring)
        have h1 : (ρ₂ ω)⁻¹ * Matrix.spectralNorm K ≤ R ^ ((17 : ℝ) / 20 + (1 : ℝ) / 20) := by
          rw [Real.rpow_add hR_pos]
          exact mul_le_mul hinv_ρ₂ hK (Matrix.spectralNorm_nonneg K) (Real.rpow_nonneg hR_pos.le _)
        have hpow : R ^ ((17 : ℝ) / 20 + (1 : ℝ) / 20) =
            R * R ^ (-(1 : ℝ) / 20) * R ^ (-(1 : ℝ) / 20) := by
          conv_rhs => lhs; lhs; rw [← Real.rpow_one R]
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
        have hrem : (ρ₂ ω)⁻¹ * Matrix.spectralNorm K ≤ r * R ^ (-(1 : ℝ) / 20) := by
          have hnn : 0 ≤ R * R ^ (-(1 : ℝ) / 20) := by positivity
          exact (h1.trans (by rw [hpow]; nlinarith [hRnegδ] :
            R ^ ((17 : ℝ) / 20 + (1 : ℝ) / 20) ≤ (R / 2) * R ^ (-(1 : ℝ) / 20))).trans
            (mul_le_mul_of_nonneg_right hr.1 (Real.rpow_nonneg hR_pos.le _))
        have hcore : r * (1 - R ^ (-(1 : ℝ) / 20)) ≤ (ρ₁ ω)⁻¹ * ‖WithLp.toLp 2 (Kᵀ *ᵥ u₁ ω)‖ := by
          linarith
        rw [le_div_iff₀ (mul_pos hrpos h1m_pos)]
        rw [inv_mul_eq_div, le_div_iff₀ (hpos (Fin.last m))] at hcore; linarith
    have hupper_prob : inverseTailProb K r ≤
        P.real {ω | ρ₂ ω ≤ R ^ (-(17 : ℝ) / 20)} +
          ∫ u, (stdGaussianMatrix (m + 1) (m + 1)).real
            {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / (r * (1 - R ^ (-(1 : ℝ) / 20)))}
            ∂(haarSphereMeasure (m + 1)) := by
      rw [← svd_fubini_prob K (r * (1 - R ^ (-(1 : ℝ) / 20))), hΨ_eq,
        Measure.real_def, Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        ((measure_mono_ae hupper_sub).trans (measure_union_le _ _))
    have hint_le : ∫ u, (stdGaussianMatrix (m + 1) (m + 1)).real
          {G | sigmaMin G ≤ ‖WithLp.toLp 2 (Kᵀ *ᵥ u)‖ / (r * (1 - R ^ (-(1 : ℝ) / 20)))}
          ∂(haarSphereMeasure (m + 1)) ≤
        (gammaCoeff (m + 1) / (r * (1 - R ^ (-(1 : ℝ) / 20)))) * haarRowNormMean K :=
      (integral_mono (integrable_sigmaMin_le_rowNorm K _)
        ((integrable_norm_transpose_mulVec K).const_mul
          (gammaCoeff (m + 1) / (r * (1 - R ^ (-(1 : ℝ) / 20))))) fun u ↦
        (square_hard_edge_upper (Nat.succ_pos m)
          (div_nonneg (norm_nonneg _) (mul_pos hrpos h1m_pos).le)).trans_eq (by ring)).trans_eq
        (by rw [integral_const_mul, haarRowNormMean_def])
    have hdiff_factor :
        gammaCoeff (m + 1) / (r * (1 - R ^ (-(1 : ℝ) / 20))) - gammaCoeff (m + 1) / r ≤
          4 * gammaCoeff (m + 1) * R ^ (-(21 : ℝ) / 20) := by
      rw [show gammaCoeff (m + 1) / (r * (1 - R ^ (-(1 : ℝ) / 20))) - gammaCoeff (m + 1) / r =
          gammaCoeff (m + 1) * (R ^ (-(1 : ℝ) / 20) / (r * (1 - R ^ (-(1 : ℝ) / 20)))) by
        rw [div_sub_div _ _ (mul_pos hrpos h1m_pos).ne' hrpos.ne']
        field_simp [hrpos.ne', h1m_pos.ne']; ring]
      have hfrac : R ^ (-(1 : ℝ) / 20) / (r * (1 - R ^ (-(1 : ℝ) / 20))) ≤
          4 * R ^ (-(21 : ℝ) / 20) := by
        refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hR_pos.le _) (by positivity)
          (by nlinarith [hr.1, h1m_ge_half] : R / 4 ≤ r * (1 - R ^ (-(1 : ℝ) / 20)))).trans_eq ?_
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]; congr 1
        conv_lhs => rhs; rw [← Real.rpow_one R]
        rw [← Real.rpow_sub hR_pos]; congr 1; ring
      linarith [mul_le_mul_of_nonneg_left hfrac (gammaCoeff_nonneg (m + 1))]
    have hmul_a := mul_le_mul hdiff_factor (haarRowNormMean_le_spectralNorm K)
      (haarRowNormMean_nonneg K) (mul_nonneg (mul_nonneg (by norm_num) (gammaCoeff_nonneg (m + 1)))
        (Real.rpow_nonneg hR_pos.le _))
    linarith [hupper_prob, svd_rho2_tail_bound hm hR_ge1, hint_le, hmul_a]

/-- **Deterministic-`K` uniform inverse-tail bound** (`eq:combined-specialized-error`, Section 9.1).
There exist absolute constants `C > 0` and `R₀ ≥ 4` such that for every `s ≥ 2`, `n : ℕ`, `R ≥ R₀`,
and every deterministic matrix `K ∈ ℝ^{s × n}` with `‖K‖ ≤ R ^ (1 / 20)`,
`supInverseTailErr R K ≤ C * (s^2 R^(-51/20) + γ_s R^(-21/20) ‖K‖ + s R^(-2) ‖K‖^2)`. -/
theorem specialized_inverse_tail_deterministic :
    ∃ C > 0, ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ (s n : ℕ), 2 ≤ s → ∀ (R : ℝ), R₀ ≤ R →
      ∀ (K : Matrix (Fin s) (Fin n) ℝ), Matrix.spectralNorm K ≤ R ^ ((1 : ℝ) / 20) →
        supInverseTailErr R K ≤
          C * ((s : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20) +
            gammaCoeff s * R ^ (-(21 : ℝ) / 20) * Matrix.spectralNorm K +
            (s : ℝ) * R ^ (-(2 : ℝ)) * Matrix.spectralNorm K ^ 2) := by
  obtain ⟨C₁, hC₁, r₀, hr₀, _, hexp⟩ := square_hard_edge_expansion
  let R₀ : ℝ := max (4 ^ 20 : ℝ) ((4 / r₀) ^ 2)
  have hR₀_ge4 : 4 ≤ R₀ := le_trans (by norm_num : (4 : ℝ) ≤ 4 ^ 20) (le_max_left _ _)
  refine ⟨max 4 (4 * C₁), lt_of_lt_of_le (by norm_num) (le_max_left _ _), R₀, hR₀_ge4,
    fun s n hs R hR K hK ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (hR₀_ge4.trans hR)
  have hR_ge1 : 1 ≤ R := by linarith [hR₀_ge4.trans hR]
  have hRnegδ : R ^ (-(1 : ℝ) / 20) ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ R ^ ((1 : ℝ) / 20) := by
      have h1 := Real.rpow_le_rpow (by positivity) (le_trans (le_max_left _ _) hR)
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 20)
      rw [← Real.rpow_natCast (4 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h1
      norm_num at h1; exact h1
    rw [show (-(1 : ℝ) / 20 : ℝ) = -((1 : ℝ) / 20) by ring, Real.rpow_neg hR_pos.le,
      inv_le_comm₀ (Real.rpow_pos_of_pos hR_pos _) (by norm_num)]; linarith
  have h2R : 2 * R ^ (-(19 : ℝ) / 20) ≤ r₀ := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hR_ge1
      (by norm_num : -(19 : ℝ) / 20 ≤ -(1 : ℝ) / 2)
    have hsqrt : 4 / r₀ ≤ R ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hR)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (4 / r₀) 2, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hinv : R ^ (-(1 : ℝ) / 2) ≤ r₀ / 4 := by
      rw [show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
        inv_le_comm₀ (Real.rpow_pos_of_pos hR_pos _) (by positivity), inv_div]; exact hsqrt
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  refine supInverseTailErr_le_of_forall hR_pos K fun r hr ↦ ?_
  have ⟨hlo, hhi⟩ := svd_pointwise_lower_upper (by omega : 1 ≤ m) hC₁ hR_pos hr hRnegδ h2R
    (fun x hx hx0 ↦ (hexp (m + 1) (Nat.succ_pos m) x hx hx0).2) hK
  rw [abs_le]
  have hC1 : (1 / 12 : ℝ) ≤ max 4 (4 * C₁) := le_trans (by norm_num) (le_max_left _ _)
  have hC2 : (4 : ℝ) ≤ max 4 (4 * C₁) := le_max_left _ _
  have hC3 : 4 * C₁ ≤ max 4 (4 * C₁) := le_max_right _ _
  have ht1 : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20) := by positivity
  have ht2 : 0 ≤ gammaCoeff (m + 1) * R ^ (-(21 : ℝ) / 20) * Matrix.spectralNorm K :=
    mul_nonneg (mul_nonneg (gammaCoeff_nonneg _) (Real.rpow_nonneg hR_pos.le _))
      (Matrix.spectralNorm_nonneg K)
  have ht3 : 0 ≤ ((m + 1 : ℕ) : ℝ) * R ^ (-(2 : ℝ)) * Matrix.spectralNorm K ^ 2 := by positivity
  constructor <;> nlinarith

end DeterministicSVDAndPointwiseBound

/-! ### 3. Quantitative Finite-Sample Bounds and Lemma `lem:specialized-inverse-tail` -/

section SpecializedInverseTail

private lemma rpow_le_one_add_rpow {x : ℝ} (hx : 0 ≤ x) {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    x ^ q ≤ 1 + x ^ p := by
  by_cases hx1 : x ≤ 1
  · linarith [Real.rpow_le_one hx hx1 hq, Real.rpow_nonneg hx p]
  · push Not at hx1; linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hqp]

private lemma pow_le_one_add_rpow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} {p : ℝ} (hkp : (k : ℝ) ≤ p) :
    x ^ k ≤ 1 + x ^ p := by
  rw [← Real.rpow_natCast x k]; exact rpow_le_one_add_rpow hx (Nat.cast_nonneg k) hkp

private lemma integrable_rpow_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : Integrable (fun ω ↦ (f ω) ^ p) μ) :
    Integrable (fun ω ↦ (f ω) ^ q) μ :=
  Integrable.mono' ((integrable_const (1 : ℝ)).add hp) (hf_meas.pow_const q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn ω) q)]
      exact rpow_le_one_add_rpow (hf_nn ω) hq hqp)

/-- **Quantitative finite-sample specialized inverse-tail bound** (Section 9.1).
There exist absolute constants `C > 0` and `R₀ ≥ 4` such that for any `s ≥ 2`, `n : ℕ`, `R ≥ R₀`,
any probability space `(Ω, μ)`, and any measurable `K : Ω → Matrix (Fin s) (Fin n) ℝ` with finite
`45`-th moment `M_45 := ∫ ω, ‖K ω‖ ^ (45 : ℝ) ∂μ`, the squared uniform error
`(supInverseTailErr R (K ω)) ^ 2` is integrable and bounded by
`C * (1 + M_45) * (s ^ 4 * R ^ (-51/10) + s * R ^ (-21/10) + s ^ 2 * R ^ (-38/10) + R ^ (-9/4))`. -/
theorem specialized_inverse_tail_quantitative :
    ∃ C > 0, ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ (s n : ℕ), 2 ≤ s → ∀ (R : ℝ), R₀ ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (K : Ω → Matrix (Fin s) (Fin n) ℝ),
        Measurable K →
        Integrable (fun ω ↦ Matrix.spectralNorm (K ω) ^ (45 : ℝ)) μ →
        Integrable (fun ω ↦ (supInverseTailErr R (K ω)) ^ 2) μ ∧
        ∫ ω, (supInverseTailErr R (K ω)) ^ 2 ∂μ ≤
          C * (1 + ∫ ω, Matrix.spectralNorm (K ω) ^ (45 : ℝ) ∂μ) *
            ((s : ℝ) ^ 4 * R ^ (-(51 : ℝ) / 10) +
              (s : ℝ) * R ^ (-(21 : ℝ) / 10) +
              (s : ℝ) ^ 2 * R ^ (-(38 : ℝ) / 10) +
              R ^ (-(9 : ℝ) / 4)) := by
  obtain ⟨C₀, _, R₀, hR₀, hdet⟩ := specialized_inverse_tail_deterministic
  let C : ℝ := max (3 * C₀ ^ 2) 8
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_right _ _), R₀, hR₀,
    fun s n hs R hR Ω _ μ _ K hK_meas hK_int ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (hR₀.trans hR)
  have hR_ge1 : 1 ≤ R := by linarith [hR₀.trans hR]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : ℝ := (s : ℝ) ^ 4 * R ^ (-(51 : ℝ) / 10) + (s : ℝ) * R ^ (-(21 : ℝ) / 10) +
      (s : ℝ) ^ 2 * R ^ (-(38 : ℝ) / 10) + R ^ (-(9 : ℝ) / 4)
  have hE_nn : 0 ≤ E := by positivity
  have hpt : ∀ ω, (supInverseTailErr R (K ω)) ^ 2 ≤
      C * (1 + Matrix.spectralNorm (K ω) ^ (45 : ℝ)) * E := by
    intro ω
    set x : ℝ := Matrix.spectralNorm (K ω)
    have hx_nn : 0 ≤ x := Matrix.spectralNorm_nonneg (K ω)
    have hx2 : x ^ 2 ≤ 1 + x ^ (45 : ℝ) := pow_le_one_add_rpow hx_nn (by norm_num)
    have hx4 : x ^ 4 ≤ 1 + x ^ (45 : ℝ) := pow_le_one_add_rpow hx_nn (by norm_num)
    have h1x : 1 ≤ 1 + x ^ (45 : ℝ) := by linarith [Real.rpow_nonneg hx_nn (45 : ℝ)]
    by_cases htrunc : x ≤ R ^ ((1 : ℝ) / 20)
    · have hsq : (supInverseTailErr R (K ω)) ^ 2 ≤
          3 * C₀ ^ 2 * (((s : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20)) ^ 2 +
            (gammaCoeff s * R ^ (-(21 : ℝ) / 20) * x) ^ 2 +
            ((s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2) ^ 2) := by
        have hsq0 := pow_le_pow_left₀ (supInverseTailErr_nonneg R (K ω))
          (hdet s n hs R hR (K ω) htrunc) 2
        rw [mul_pow] at hsq0
        have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        exact hsq0.trans ((mul_le_mul_of_nonneg_left (h3 _ _ _) (sq_nonneg C₀)).trans_eq (by ring))
      have ht1 : ((s : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20)) ^ 2 = (s : ℝ) ^ 4 * R ^ (-(51 : ℝ) / 10) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (R ^ (-(51 : ℝ) / 20)) 2,
          ← Real.rpow_mul hR_pos.le]; norm_num
      have ht2 : (gammaCoeff s * R ^ (-(21 : ℝ) / 20) * x) ^ 2 ≤
          (s : ℝ) * R ^ (-(21 : ℝ) / 10) * (1 + x ^ (45 : ℝ)) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (R ^ (-(21 : ℝ) / 20)) 2,
          ← Real.rpow_mul hR_pos.le, show (-(21 : ℝ) / 20) * (2 : ℕ) = -(21 : ℝ) / 10 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (gammaCoeff_sq_le s)
          (Real.rpow_nonneg hR_pos.le _)) hx2 (sq_nonneg x) (by positivity)
      have ht3 : ((s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2) ^ 2 ≤
          (s : ℝ) ^ 2 * R ^ (-(38 : ℝ) / 10) * (1 + x ^ (45 : ℝ)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (R ^ (-(2 : ℝ))) 2,
          ← Real.rpow_mul hR_pos.le]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)) (sq_nonneg (s : ℝ)))
          hx4 (pow_nonneg hx_nn 4) (by positivity)
      have hsum : ((s : ℝ) ^ 2 * R ^ (-(51 : ℝ) / 20)) ^ 2 +
            (gammaCoeff s * R ^ (-(21 : ℝ) / 20) * x) ^ 2 +
            ((s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2) ^ 2 ≤ (1 + x ^ (45 : ℝ)) * E := by
        have h1' := le_mul_of_one_le_right (by positivity :
          0 ≤ (s : ℝ) ^ 4 * R ^ (-(51 : ℝ) / 10)) h1x
        have h4' : 0 ≤ (1 + x ^ (45 : ℝ)) * R ^ (-(9 : ℝ) / 4) := by positivity
        simp only [E]; linarith
      exact (hsq.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq (by ring))
    · push Not at htrunc
      have hsq : (supInverseTailErr R (K ω)) ^ 2 ≤ 2 + 8 * (s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2 := by
        refine (supInverseTailErr_sq_le_global hR_pos (K ω)).trans_eq ?_
        rw [Real.rpow_neg hR_pos.le, Real.rpow_two]; ring
      have hratio : 1 ≤ x / R ^ ((1 : ℝ) / 20) :=
        (one_le_div (Real.rpow_pos_of_pos hR_pos _)).mpr htrunc.le
      have hmarkov1 : 1 ≤ R ^ (-(9 : ℝ) / 4) * x ^ (45 : ℝ) := by
        have h1 := Real.one_le_rpow hratio (by norm_num : (0 : ℝ) ≤ 45)
        rw [Real.div_rpow hx_nn (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
          div_eq_mul_inv, mul_comm, ← Real.rpow_neg hR_pos.le] at h1
        exact h1.trans_eq (by congr 2; norm_num)
      have hmarkov2 : x ^ 2 ≤ R ^ (-(43 : ℝ) / 20) * x ^ (45 : ℝ) := by
        refine (le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_rpow hratio (by norm_num :
          (0 : ℝ) ≤ 43))).trans_eq ?_
        rw [Real.div_rpow hx_nn (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
          ← Real.rpow_natCast x 2, mul_div_assoc',
          ← Real.rpow_add (lt_of_lt_of_le (Real.rpow_pos_of_pos hR_pos _) htrunc.le),
          div_eq_mul_inv, mul_comm, ← Real.rpow_neg hR_pos.le]
        congr 2 <;> norm_num
      have hcomb2 : (s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2 ≤
          (s : ℝ) * R ^ (-(21 : ℝ) / 10) * x ^ (45 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hmarkov2 (by positivity : 0 ≤ (s : ℝ) * R ^ (-(2 : ℝ)))
        have h2 : R ^ (-(2 : ℝ)) * R ^ (-(43 : ℝ) / 20) ≤ R ^ (-(21 : ℝ) / 10) := by
          rw [← Real.rpow_add hR_pos]; exact Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hs_pos.le)
          (Real.rpow_nonneg hx_nn (45 : ℝ))
        linarith
      have hstep : 2 + 8 * (s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2 ≤ 8 * ((1 + x ^ (45 : ℝ)) * E) := by
        have ha : 2 ≤ 8 * (1 + x ^ (45 : ℝ)) * R ^ (-(9 : ℝ) / 4) := by
          nlinarith [hmarkov1, Real.rpow_nonneg hR_pos.le (-(9 : ℝ) / 4)]
        have hb : 8 * (s : ℝ) * R ^ (-(2 : ℝ)) * x ^ 2 ≤
            8 * (1 + x ^ (45 : ℝ)) * ((s : ℝ) * R ^ (-(21 : ℝ) / 10)) := by
          linarith [mul_le_mul_of_nonneg_left (by linarith : x ^ (45 : ℝ) ≤ 1 + x ^ (45 : ℝ))
            (by positivity : 0 ≤ 8 * (s : ℝ) * R ^ (-(21 : ℝ) / 10))]
        have hc : 0 ≤ 8 * (1 + x ^ (45 : ℝ)) *
            ((s : ℝ) ^ 4 * R ^ (-(51 : ℝ) / 10) + (s : ℝ) ^ 2 * R ^ (-(38 : ℝ) / 10)) := by
          positivity
        simp only [E]; linarith
      exact (hsq.trans hstep).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)).trans_eq (by ring))
  have hint_dom : Integrable (fun ω ↦ C * (1 + Matrix.spectralNorm (K ω) ^ (45 : ℝ)) * E) μ :=
    ((((integrable_const (1 : ℝ)).add hK_int).const_mul C).mul_const E).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint_sq : Integrable (fun ω ↦ (supInverseTailErr R (K ω)) ^ 2) μ :=
    Integrable.mono' hint_dom
      (((measurable_supInverseTailErr s n hR_pos).comp hK_meas).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint_sq, (integral_mono hint_sq hint_dom hpt).trans_eq ?_⟩
  rw [integral_mul_const, integral_const_mul, integral_add (integrable_const _) hK_int]; simp [E]

private lemma eventually_ge_of_exp_le {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hR : ∀ᶠ (s : ℕ) in Filter.atTop, Real.exp (c * (s : ℝ)) ≤ R s) (R₀ : ℝ) :
    ∀ᶠ (s : ℕ) in Filter.atTop, R₀ ≤ R s := by
  have hexp_top : Filter.Tendsto (fun s : ℕ ↦ Real.exp (c * (s : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  filter_upwards [hR, hexp_top.eventually_ge_atTop R₀] with s hs hge using hge.trans hs

private lemma tendsto_pow_mul_rpow_neg_zero {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hR : ∀ᶠ (s : ℕ) in Filter.atTop, Real.exp (c * (s : ℝ)) ≤ R s)
    (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) ^ k * (R s) ^ (-b)) Filter.atTop (nhds 0) := by
  have hexp_lim : Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) ^ k * Real.exp (-(b * c) * (s : ℝ)))
      Filter.atTop (nhds 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.Tendsto.const_mul_atTop (mul_pos hb hc) tendsto_natCast_atTop_atTop)
    refine (by simpa using h2.const_mul ((b * c) ^ (-(k : ℤ))) :
      Filter.Tendsto (fun s : ℕ ↦ (b * c) ^ (-(k : ℤ)) *
        (((b * c) * (s : ℝ)) ^ k * Real.exp (-((b * c) * (s : ℝ)))))
        Filter.atTop (nhds 0)).congr fun s ↦ ?_
    rw [mul_pow, zpow_neg, zpow_natCast, neg_mul]; field_simp [(mul_pos hb hc).ne']
  refine squeeze_zero' (hR.mono fun s hs ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k)
      (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos _) hs).le _))
    (hR.mono fun s hs ↦ ?_) hexp_lim
  have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hs (by linarith : -b ≤ 0)
  rw [← Real.exp_mul, show c * (s : ℝ) * (-b) = -(b * c) * (s : ℝ) by ring] at h1
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg s) k)

/-- **Uniform specialized inverse-tail asymptotic** (Lemma `lem:specialized-inverse-tail`,
`eq:uniform-specialized-inverse-tail`). -/
theorem uniform_specialized_inverse_tail
    (n : ℕ → ℕ) (Ω : ℕ → Type*) [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (K : ∀ s, Ω s → Matrix (Fin s) (Fin (n s)) ℝ) (hK_meas : ∀ s, Measurable (K s))
    (hK_ge : ∀ s ω, ((K s ω) * (K s ω)ᵀ - 1).PosSemidef)
    (hK_mom : ∀ p : ℝ, 0 < p → ∃ s₀ : ℕ, ∃ C > 0, ∀ s ≥ s₀,
      Integrable (fun ω ↦ Matrix.spectralNorm (K s ω) ^ p) (μ s) ∧
        ∫ ω, Matrix.spectralNorm (K s ω) ^ p ∂(μ s) ≤ C)
    (R : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hR : ∀ᶠ (s : ℕ) in Filter.atTop, Real.exp (c * (s : ℝ)) ≤ R s) :
    Filter.Tendsto
      (fun s : ℕ ↦ (∫ ω, (supInverseTailErr (R s) (K s ω)) ^ 2 ∂(μ s)) / ((s : ℝ) / (R s) ^ 2))
      Filter.atTop (nhds 0) := by
  obtain ⟨C₀, hC₀, R₀, hR₀, hquant⟩ := specialized_inverse_tail_quantitative
  obtain ⟨s₀, C₄₅, _, hmom45⟩ := hK_mom 45 (by norm_num)
  have hR_large := eventually_ge_of_exp_le hc hR R₀
  let upper : ℕ → ℝ := fun s ↦ 2 * C₀ * C₄₅ * ((s : ℝ) ^ 3 * (R s) ^ (-(31 : ℝ) / 10) +
      (R s) ^ (-(1 : ℝ) / 10) + (s : ℝ) * (R s) ^ (-(18 : ℝ) / 10) + (R s) ^ (-(1 : ℝ) / 4))
  have hupper_lim : Filter.Tendsto upper Filter.atTop (nhds 0) := by
    have h := ((((tendsto_pow_mul_rpow_neg_zero hc hR 3 (b := (31 : ℝ) / 10) (by norm_num)).add
      (tendsto_pow_mul_rpow_neg_zero hc hR 0 (b := (1 : ℝ) / 10) (by norm_num))).add
      (tendsto_pow_mul_rpow_neg_zero hc hR 1 (b := (18 : ℝ) / 10) (by norm_num))).add
      (tendsto_pow_mul_rpow_neg_zero hc hR 0 (b := (1 : ℝ) / 4) (by norm_num)))
    rw [zero_add, zero_add, zero_add] at h
    simpa [upper] using
      (h.congr fun s ↦ by simp only [pow_zero, pow_one, one_mul, neg_div]).const_mul (2 * C₀ * C₄₅)
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [hR_large, Filter.eventually_ge_atTop 2] with s hRs hs2
    have hRpos : 0 < R s := lt_of_lt_of_le (by norm_num) (hR₀.trans hRs)
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  · filter_upwards [hR_large, Filter.eventually_ge_atTop (max s₀ 2)] with s hRs hs_max
    have hs2 : 2 ≤ s := le_trans (le_max_right _ _) hs_max
    have hRpos : 0 < R s := lt_of_lt_of_le (by norm_num) (hR₀.trans hRs)
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    obtain ⟨hint45, hbd45⟩ := hmom45 s (le_trans (le_max_left _ _) hs_max)
    have h1_le_int : 1 ≤ ∫ ω, Matrix.spectralNorm (K s ω) ^ (45 : ℝ) ∂(μ s) := by
      simpa using integral_mono (integrable_const 1) hint45 fun ω ↦
        Real.one_le_rpow (one_le_spectralNorm_of_posSemidef (by omega) (hK_ge s ω)) (by norm_num)
    have hq := (hquant s (n s) hs2 (R s) hRs (μ s) (K s) (hK_meas s) hint45).2
    let S := (s : ℝ) ^ 4 * (R s) ^ (-(51 : ℝ) / 10) + (s : ℝ) * (R s) ^ (-(21 : ℝ) / 10) +
      (s : ℝ) ^ 2 * (R s) ^ (-(38 : ℝ) / 10) + (R s) ^ (-(9 : ℝ) / 4)
    have hdiv_le : (∫ ω, (supInverseTailErr (R s) (K s ω)) ^ 2 ∂(μ s)) / ((s : ℝ) / (R s) ^ 2) ≤
        (C₀ * (2 * C₄₅) * S) / ((s : ℝ) / (R s) ^ 2) :=
      div_le_div_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC₀.le) (by positivity))) (by positivity)
    refine hdiv_le.trans ?_
    have hrpow2 : (R s) ^ 2 = (R s) ^ (2 : ℝ) := (Real.rpow_two (R s)).symm
    have hrew : S / ((s : ℝ) / (R s) ^ 2) =
        (s : ℝ) ^ 3 * (R s) ^ (-(31 : ℝ) / 10) + (R s) ^ (-(1 : ℝ) / 10) +
          (s : ℝ) * (R s) ^ (-(18 : ℝ) / 10) + (s : ℝ)⁻¹ * (R s) ^ (-(1 : ℝ) / 4) := by
      simp only [S]
      rw [div_div_eq_mul_div, add_mul, add_mul, add_mul, add_div, add_div, add_div,
        show (s : ℝ) ^ 4 * (R s) ^ (-(51 : ℝ) / 10) * (R s) ^ 2 / (s : ℝ) =
          (s : ℝ) ^ 3 * (R s) ^ (-(31 : ℝ) / 10) by
            rw [mul_assoc, hrpow2, ← Real.rpow_add hRpos]; norm_num; field_simp [hspos.ne'],
        show (s : ℝ) * (R s) ^ (-(21 : ℝ) / 10) * (R s) ^ 2 / (s : ℝ) = (R s) ^ (-(1 : ℝ) / 10) by
            rw [mul_assoc, hrpow2, ← Real.rpow_add hRpos]; norm_num; field_simp [hspos.ne'],
        show (s : ℝ) ^ 2 * (R s) ^ (-(38 : ℝ) / 10) * (R s) ^ 2 / (s : ℝ) =
          (s : ℝ) * (R s) ^ (-(18 : ℝ) / 10) by
            rw [mul_assoc, hrpow2, ← Real.rpow_add hRpos]; norm_num; field_simp [hspos.ne'],
        show (R s) ^ (-(9 : ℝ) / 4) * (R s) ^ 2 / (s : ℝ) = (s : ℝ)⁻¹ * (R s) ^ (-(1 : ℝ) / 4) by
            rw [hrpow2, ← Real.rpow_add hRpos, div_eq_inv_mul]; norm_num]
    rw [mul_div_assoc, hrew]
    have hsinv : (s : ℝ)⁻¹ * (R s) ^ (-(1 : ℝ) / 4) ≤ (R s) ^ (-(1 : ℝ) / 4) :=
      mul_le_of_le_one_left (Real.rpow_nonneg hRpos.le _) (inv_le_one_of_one_le₀ hs1)
    have hCpos : 0 ≤ 2 * C₀ * C₄₅ := by linarith [mul_pos hC₀ (by linarith : 0 < C₄₅)]
    simp only [upper]; nlinarith

end SpecializedInverseTail

/-! ### 4. Quantitative Threshold Shift and Random-Threshold Corollary -/

section ThresholdShift

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
      ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt ((∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ)) := by
  have hint : Integrable (fun ω ↦ f ω * g ω) μ := Integrable.mono' (hf2.add hg2)
    (hf_meas.mul hg_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (hg_nn ω)), Pi.add_apply]
      nlinarith [sq_nonneg (f ω - g ω)])
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ; set B : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hbound : ∀ t : ℝ, 0 < t → ∫ ω, f ω * g ω ∂μ ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    have hpt : ∀ ω, f ω * g ω ≤ (t / 2) * (f ω) ^ 2 + (1 / (2 * t)) * (g ω) ^ 2 := fun ω ↦ by
      have h2 := div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (t * f ω - g ω)] :
          2 * t * (f ω * g ω) ≤ t ^ 2 * (f ω) ^ 2 + (g ω) ^ 2) (by positivity : (0 : ℝ) ≤ 2 * t)
      have h3 : 2 * t * (f ω * g ω) / (2 * t) = f ω * g ω := by field_simp [ht.ne']
      have h4 : (t ^ 2 * (f ω) ^ 2 + (g ω) ^ 2) / (2 * t) =
          (t / 2) * (f ω) ^ 2 + (1 / (2 * t)) * (g ω) ^ 2 := by field_simp [ht.ne']
      linarith
    have hle := integral_mono hint ((hf2.const_mul (t / 2)).add (hg2.const_mul (1 / (2 * t)))) hpt
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add (hf2.const_mul _) (hg2.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hbound ((B + 1) / (2 * ε)) (by positivity)
    rw [hA0, mul_zero, zero_add, show 1 / (2 * ((B + 1) / (2 * ε))) * B = ε * (B / (B + 1)) by
      field_simp [hε.ne', (by positivity : (0 : ℝ) < B + 1).ne']] at h
    nlinarith [(div_le_one (by positivity : (0 : ℝ) < B + 1)).mpr (by linarith : B ≤ B + 1)]
  · by_cases hB0 : B = 0
    · rw [hB0, mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hbound (2 * ε / A) (by positivity)
      rw [hB0, mul_zero, add_zero] at h; rw [zero_add]
      exact h.trans_eq (by field_simp [hApos.ne'])
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      refine (hbound (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))).trans_eq ?_
      rw [Real.sqrt_div hB_nn, Real.sqrt_mul hA_nn]
      field_simp [(Real.sqrt_pos.mpr hApos).ne', (Real.sqrt_pos.mpr hBpos).ne']
      nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]

/-- **Quantitative additive threshold shift bound** (Section 9.1).
For `s n : ℕ`, `R > 0`, probability space `(Ω, μ)`, measurable `K`, `D ≥ 0`, `|θ| ≤ 1` with finite
4th moments of `‖K‖` and `D`, bounds `∫ (Ψ_s(K; R + θ D) - Ψ_s(K; R))^2 ∂μ` by
`8 ∫ supErr^2 + 8 (s / R^4) √(M_4(K) M_4(D)) + 16 M_4(D) / R^4`. -/
theorem inverse_tail_threshold_shift_quantitative {s n : ℕ} {R : ℝ} (hR : 0 < R)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → Matrix (Fin s) (Fin n) ℝ) (D θ : Ω → ℝ)
    (hK_meas : Measurable K) (hD_meas : Measurable D) (hθ_meas : Measurable θ)
    (hD_nonneg : ∀ ω, 0 ≤ D ω) (hθ_le : ∀ ω, |θ ω| ≤ 1)
    (hK_int4 : Integrable (fun ω ↦ Matrix.spectralNorm (K ω) ^ (4 : ℝ)) μ)
    (hD_int4 : Integrable (fun ω ↦ (D ω) ^ (4 : ℝ)) μ) :
    Integrable (fun ω ↦ (inverseTailProb (K ω) (R + θ ω * D ω) -
      inverseTailProb (K ω) R) ^ 2) μ ∧
    ∫ ω, (inverseTailProb (K ω) (R + θ ω * D ω) - inverseTailProb (K ω) R) ^ 2 ∂μ ≤
      8 * (∫ ω, (supInverseTailErr R (K ω)) ^ 2 ∂μ) +
        8 * ((s : ℝ) / R ^ 4) *
          Real.sqrt ((∫ ω, Matrix.spectralNorm (K ω) ^ (4 : ℝ) ∂μ) *
            (∫ ω, (D ω) ^ (4 : ℝ) ∂μ)) +
        16 * (∫ ω, (D ω) ^ (4 : ℝ) ∂μ) / R ^ 4 := by
  have hK_norm_meas := continuous_spectralNorm.measurable.comp hK_meas
  have hK_int2 : Integrable (fun ω ↦ Matrix.spectralNorm (K ω) ^ 2) μ :=
    (integrable_rpow_of_le hK_norm_meas (fun ω ↦ Matrix.spectralNorm_nonneg (K ω))
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) hK_int4).congr
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_two _)
  have hsup_int2 : Integrable (fun ω ↦ (supInverseTailErr R (K ω)) ^ 2) μ :=
    Integrable.mono' ((integrable_const (2 : ℝ)).add (hK_int2.const_mul (8 * (s : ℝ) / R ^ 2)))
      (((measurable_supInverseTailErr s n hR).comp hK_meas).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        exact supInverseTailErr_sq_le_global hR (K ω))
  have hdiff_le1 : ∀ ω, |inverseTailProb (K ω) (R + θ ω * D ω) - inverseTailProb (K ω) R| ≤ 1 :=
    fun ω ↦ abs_le.mpr ⟨by linarith [inverseTailProb_nonneg (K ω) (R + θ ω * D ω),
        inverseTailProb_le_one (K ω) R],
      by linarith [inverseTailProb_le_one (K ω) (R + θ ω * D ω),
        inverseTailProb_nonneg (K ω) R]⟩
  have hdiff_int : Integrable (fun ω ↦
      (inverseTailProb (K ω) (R + θ ω * D ω) - inverseTailProb (K ω) R) ^ 2) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((((measurable_inverseTailProb_uncurry s n).comp
          (hK_meas.prodMk (measurable_const.add (hθ_meas.mul hD_meas)))).sub
        ((measurable_inverseTailProb_uncurry s n).comp
          (hK_meas.prodMk measurable_const))).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hdiff_le1 ω) 2)
  have hrpow4 : ∀ x : ℝ, x ^ (4 : ℝ) = (x ^ 2) ^ 2 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (f := fun ω ↦ Matrix.spectralNorm (K ω) ^ 2) (g := fun ω ↦ (D ω) ^ 2)
    (hK_norm_meas.pow_const 2) (hD_meas.pow_const 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (hK_int4.congr (Filter.Eventually.of_forall fun ω ↦ hrpow4 _))
    (hD_int4.congr (Filter.Eventually.of_forall fun ω ↦ hrpow4 _))
  have hpt : ∀ ω, (inverseTailProb (K ω) (R + θ ω * D ω) - inverseTailProb (K ω) R) ^ 2 ≤
      8 * (supInverseTailErr R (K ω)) ^ 2 +
        8 * ((s : ℝ) / R ^ 4) * (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2) +
        (16 / R ^ 4) * (D ω) ^ (4 : ℝ) := by
    intro ω
    by_cases hD : D ω ≤ R / 2
    · set Rt : ℝ := R + θ ω * D ω
      have hθD : |θ ω * D ω| ≤ R / 2 := by
        rw [abs_mul, abs_of_nonneg (hD_nonneg ω)]
        exact (mul_le_mul_of_nonneg_right (hθ_le ω) (hD_nonneg ω)).trans (by linarith)
      have hRt_mem : Rt ∈ Set.Icc (R / 2) (2 * R) :=
        let hab := abs_le.mp hθD; ⟨by linarith, by linarith⟩
      have hRt_pos : 0 < Rt := lt_of_lt_of_le (by positivity) hRt_mem.1
      have hinv_diff : |1 / Rt - 1 / R| ≤ 2 * D ω / R ^ 2 := by
        rw [show 1 / Rt - 1 / R = -(θ ω * D ω) / (Rt * R) by
          field_simp [hRt_pos.ne', hR.ne']; simp only [Rt]; ring,
          abs_div, abs_neg, abs_of_pos (mul_pos hRt_pos hR)]
        have hnum : |θ ω * D ω| ≤ D ω := by
          rw [abs_mul, abs_of_nonneg (hD_nonneg ω)]
          exact mul_le_of_le_one_left (hD_nonneg ω) (hθ_le ω)
        exact (div_le_div₀ (hD_nonneg ω) hnum (by positivity)
          (by nlinarith [hRt_mem.1] : R ^ 2 / 2 ≤ Rt * R)).trans_eq (by ring)
      have htri : |inverseTailProb (K ω) Rt - inverseTailProb (K ω) R| ≤
          2 * supInverseTailErr R (K ω) +
            gammaCoeff s * Matrix.spectralNorm (K ω) * (2 * D ω / R ^ 2) := by
        rw [show inverseTailProb (K ω) Rt - inverseTailProb (K ω) R =
            (inverseTailProb (K ω) Rt - gammaCoeff s / Rt * haarRowNormMean (K ω)) -
              (inverseTailProb (K ω) R - gammaCoeff s / R * haarRowNormMean (K ω)) +
              gammaCoeff s * haarRowNormMean (K ω) * (1 / Rt - 1 / R) by ring]
        have h1 := abs_sub_le_supInverseTailErr hR hRt_mem (K ω)
        have h2 := abs_sub_le_supInverseTailErr hR (r := R) ⟨by linarith, by linarith⟩ (K ω)
        have h3 : |gammaCoeff s * haarRowNormMean (K ω) * (1 / Rt - 1 / R)| ≤
            gammaCoeff s * Matrix.spectralNorm (K ω) * (2 * D ω / R ^ 2) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (gammaCoeff_nonneg s)
            (haarRowNormMean_nonneg (K ω)))]
          have hγn := gammaCoeff_nonneg s; have hKn := Matrix.spectralNorm_nonneg (K ω)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (haarRowNormMean_le_spectralNorm (K ω)) hγn)
            hinv_diff (abs_nonneg _) (by positivity)
        have h4 := (abs_add_le ((inverseTailProb (K ω) Rt -
            gammaCoeff s / Rt * haarRowNormMean (K ω)) -
            (inverseTailProb (K ω) R - gammaCoeff s / R * haarRowNormMean (K ω)))
            (gammaCoeff s * haarRowNormMean (K ω) * (1 / Rt - 1 / R))).trans
          (add_le_add (abs_sub _ _) le_rfl)
        linarith
      have hsq0 := pow_le_pow_left₀ (abs_nonneg _) htri 2; rw [sq_abs] at hsq0
      have h2 : (2 * supInverseTailErr R (K ω) +
          gammaCoeff s * Matrix.spectralNorm (K ω) * (2 * D ω / R ^ 2)) ^ 2 ≤
          8 * (supInverseTailErr R (K ω)) ^ 2 +
            8 * (gammaCoeff s ^ 2 / R ^ 4) * (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2) := by
        have hid : (gammaCoeff s * Matrix.spectralNorm (K ω) * (2 * D ω / R ^ 2)) ^ 2 =
            4 * (gammaCoeff s ^ 2 / R ^ 4) * (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2) := by ring
        nlinarith [sq_nonneg (2 * supInverseTailErr R (K ω) -
          gammaCoeff s * Matrix.spectralNorm (K ω) * (2 * D ω / R ^ 2)), hid]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (gammaCoeff_sq_le s) (pow_nonneg hR.le 4))
        (by norm_num : (0 : ℝ) ≤ 8))
        (mul_nonneg (sq_nonneg (Matrix.spectralNorm (K ω))) (sq_nonneg (D ω)))
      have h4 : 0 ≤ (16 / R ^ 4) * (D ω) ^ (4 : ℝ) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (hD_nonneg ω) _)
      linarith
    · push Not at hD
      have h1 : (inverseTailProb (K ω) (R + θ ω * D ω) - inverseTailProb (K ω) R) ^ 2 ≤ 1 := by
        rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hdiff_le1 ω) 2
      have h2 : 1 ≤ (16 / R ^ 4) * (D ω) ^ (4 : ℝ) :=
        (one_le_pow₀ (n := 4) ((one_le_div hR).mpr (by linarith : R ≤ 2 * D ω))).trans_eq
          (by rw [hrpow4]; ring)
      have hnn1 : 0 ≤ 8 * (supInverseTailErr R (K ω)) ^ 2 := by positivity
      have hnn2 : 0 ≤ 8 * ((s : ℝ) / R ^ 4) * (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2) := by
        positivity
      linarith
  refine ⟨hdiff_int, ?_⟩
  have hint1 : Integrable (fun ω ↦ 8 * (supInverseTailErr R (K ω)) ^ 2) μ := hsup_int2.const_mul 8
  have hint2 : Integrable (fun ω ↦ 8 * ((s : ℝ) / R ^ 4) *
      (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2)) μ := hcs.1.const_mul _
  have hint3 : Integrable (fun ω ↦ (16 / R ^ 4) * (D ω) ^ (4 : ℝ)) μ := hD_int4.const_mul _
  have hint12 : Integrable (fun ω ↦ 8 * (supInverseTailErr R (K ω)) ^ 2 +
      8 * ((s : ℝ) / R ^ 4) * (Matrix.spectralNorm (K ω) ^ 2 * (D ω) ^ 2)) μ := hint1.add hint2
  have hint_mono := integral_mono hdiff_int (hint12.add hint3) hpt
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have hcs_eq : Real.sqrt ((∫ ω, (Matrix.spectralNorm (K ω) ^ 2) ^ 2 ∂μ) *
        (∫ ω, ((D ω) ^ 2) ^ 2 ∂μ)) =
      Real.sqrt ((∫ ω, Matrix.spectralNorm (K ω) ^ (4 : ℝ) ∂μ) * (∫ ω, (D ω) ^ (4 : ℝ) ∂μ)) := by
    congr 2 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hrpow4 _).symm)
  have hmul_cs := mul_le_mul_of_nonneg_left (hcs.2.trans_eq hcs_eq)
    (by positivity : 0 ≤ 8 * ((s : ℝ) / R ^ 4))
  have hdiv16 : (16 / R ^ 4) * ∫ ω, (D ω) ^ (4 : ℝ) ∂μ =
      16 * (∫ ω, (D ω) ^ (4 : ℝ) ∂μ) / R ^ 4 := by ring
  linarith

/-- **Quantitative stability under an additive threshold shift**
(Lemma `lem:inverse-tail-threshold-shift`, `eq:quantitative-threshold-shift`). -/
theorem inverse_tail_threshold_shift
    (n : ℕ → ℕ) (Ω : ℕ → Type*) [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (K : ∀ s, Ω s → Matrix (Fin s) (Fin (n s)) ℝ) (hK_meas : ∀ s, Measurable (K s))
    (hK_ge : ∀ s ω, ((K s ω) * (K s ω)ᵀ - 1).PosSemidef)
    (hK_mom : ∀ p : ℝ, 0 < p → ∃ s₀ : ℕ, ∃ C > 0, ∀ s ≥ s₀,
      Integrable (fun ω ↦ Matrix.spectralNorm (K s ω) ^ p) (μ s) ∧
        ∫ ω, Matrix.spectralNorm (K s ω) ^ p ∂(μ s) ≤ C)
    (R : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hR : ∀ᶠ (s : ℕ) in Filter.atTop, Real.exp (c * (s : ℝ)) ≤ R s)
    (D : ∀ s, Ω s → ℝ) (hD_meas : ∀ s, Measurable (D s)) (hD_nonneg : ∀ s ω, 0 ≤ D s ω) (A : ℝ)
    (hD_mom : ∀ p : ℝ, 0 < p → ∃ s₀ : ℕ, ∃ C > 0, ∀ s ≥ s₀,
      Integrable (fun ω ↦ (D s ω) ^ p) (μ s) ∧
        ∫ ω, (D s ω) ^ p ∂(μ s) ≤ C * (s : ℝ) ^ (A * p))
    (θ : ∀ s, Ω s → ℝ) (hθ_meas : ∀ s, Measurable (θ s)) (hθ_le : ∀ s ω, |θ s ω| ≤ 1) :
    Filter.Tendsto
      (fun s : ℕ ↦ (∫ ω, (inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
        inverseTailProb (K s ω) (R s)) ^ 2 ∂(μ s)) / ((s : ℝ) / (R s) ^ 2))
      Filter.atTop (nhds 0) := by
  have hsup_lim := uniform_specialized_inverse_tail n Ω μ K hK_meas hK_ge hK_mom R c hc hR
  obtain ⟨s₁, C_K, hC_K, hK4⟩ := hK_mom 4 (by norm_num)
  obtain ⟨s₂, C_D, hC_D, hD4⟩ := hD_mom 4 (by norm_num)
  let kA : ℕ := ⌈max A 0 * 4⌉₊
  have hkA_ge : A * 4 ≤ (kA : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left A 0) (by norm_num)).trans (Nat.le_ceil _)
  let upper : ℕ → ℝ := fun s ↦
    8 * ((∫ ω, (supInverseTailErr (R s) (K s ω)) ^ 2 ∂(μ s)) / ((s : ℝ) / (R s) ^ 2)) +
      (8 * Real.sqrt (C_K * C_D) + 16 * C_D) * ((s : ℝ) ^ kA * (R s) ^ (-(2 : ℝ)))
  have hupper_lim : Filter.Tendsto upper Filter.atTop (nhds 0) := by
    have h1 := (hsup_lim.const_mul 8).add
      ((tendsto_pow_mul_rpow_neg_zero hc hR kA (b := 2) (by norm_num)).const_mul
        (8 * Real.sqrt (C_K * C_D) + 16 * C_D))
    simpa [upper] using h1
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [hR, Filter.eventually_ge_atTop 1] with s hRs hs1
    have hRpos : 0 < R s := lt_of_lt_of_le (Real.exp_pos _) hRs
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  · filter_upwards [hR, Filter.eventually_ge_atTop (max (max s₁ s₂) 1)] with s hRs hs_max
    have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs_max
    have hRpos : 0 < R s := lt_of_lt_of_le (Real.exp_pos _) hRs
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    obtain ⟨hK_int4, hK_bd4⟩ := hK4 s (by omega)
    obtain ⟨hD_int4, hD_bd4⟩ := hD4 s (by omega)
    have hq := (inverse_tail_threshold_shift_quantitative hRpos (μ s) (K s) (D s) (θ s)
      (hK_meas s) (hD_meas s) (hθ_meas s) (hD_nonneg s) (hθ_le s) hK_int4 hD_int4).2
    set MK := ∫ ω, Matrix.spectralNorm (K s ω) ^ (4 : ℝ) ∂(μ s)
    set MD := ∫ ω, (D s ω) ^ (4 : ℝ) ∂(μ s)
    have hMD_nn : 0 ≤ MD := integral_nonneg fun ω ↦ Real.rpow_nonneg (hD_nonneg s ω) _
    have hD_bd4' : MD ≤ C_D * (s : ℝ) ^ kA :=
      hD_bd4.trans (mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast (s : ℝ) kA]
        exact Real.rpow_le_rpow_of_exponent_le hs_ge1 hkA_ge) hC_D.le)
    have hsqrt_le : Real.sqrt (MK * MD) ≤ Real.sqrt (C_K * C_D) * (s : ℝ) ^ kA := by
      have h1 : MK * MD ≤ (C_K * C_D) * ((s : ℝ) ^ kA) ^ 2 :=
        ((mul_le_mul hK_bd4 hD_bd4' hMD_nn hC_K.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hs_ge1) two_ne_zero)
            (mul_nonneg hC_K.le hC_D.le))
      exact (Real.sqrt_le_sqrt h1).trans_eq
        (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hspos.le kA)])
    refine (div_le_div_of_nonneg_right hq (by positivity : 0 ≤ (s : ℝ) / (R s) ^ 2)).trans ?_
    have hrpow_neg2 : (R s) ^ (-(2 : ℝ)) = 1 / (R s) ^ 2 := by
      rw [Real.rpow_neg hRpos.le, Real.rpow_two, one_div]
    rw [add_div, add_div, mul_div_assoc]
    have hterm2 : 8 * ((s : ℝ) / (R s) ^ 4) * Real.sqrt (MK * MD) / ((s : ℝ) / (R s) ^ 2) ≤
        8 * Real.sqrt (C_K * C_D) * ((s : ℝ) ^ kA * (R s) ^ (-(2 : ℝ))) := by
      rw [show 8 * ((s : ℝ) / (R s) ^ 4) * Real.sqrt (MK * MD) / ((s : ℝ) / (R s) ^ 2) =
          8 / (R s) ^ 2 * Real.sqrt (MK * MD) by field_simp [hspos.ne', hRpos.ne'], hrpow_neg2]
      linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 8 / (R s) ^ 2),
        show 8 / (R s) ^ 2 * (Real.sqrt (C_K * C_D) * (s : ℝ) ^ kA) =
          8 * Real.sqrt (C_K * C_D) * ((s : ℝ) ^ kA * (1 / (R s) ^ 2)) by ring]
    have hterm3 : 16 * MD / (R s) ^ 4 / ((s : ℝ) / (R s) ^ 2) ≤
        16 * C_D * ((s : ℝ) ^ kA * (R s) ^ (-(2 : ℝ))) := by
      rw [show 16 * MD / (R s) ^ 4 / ((s : ℝ) / (R s) ^ 2) =
          (16 / ((s : ℝ) * (R s) ^ 2)) * MD by field_simp [hspos.ne', hRpos.ne'], hrpow_neg2]
      have h1 : 16 / ((s : ℝ) * (R s) ^ 2) ≤ 16 / (R s) ^ 2 := div_le_div_of_nonneg_left
        (by norm_num) (sq_pos_of_pos hRpos) (le_mul_of_one_le_left (sq_nonneg _) hs_ge1)
      linarith [mul_le_mul h1 hD_bd4' hMD_nn (by positivity),
        show 16 / (R s) ^ 2 * (C_D * (s : ℝ) ^ kA) =
          16 * C_D * ((s : ℝ) ^ kA * (1 / (R s) ^ 2)) by ring]
    simp only [upper]; linarith

/-- **Random-threshold inverse-tail asymptotic** (Corollary `cor:random-threshold-inverse-tail`,
`eq:random-threshold-inverse-tail`). -/
theorem random_threshold_inverse_tail
    (n : ℕ → ℕ) (Ω : ℕ → Type*) [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (K : ∀ s, Ω s → Matrix (Fin s) (Fin (n s)) ℝ) (hK_meas : ∀ s, Measurable (K s))
    (hK_ge : ∀ s ω, ((K s ω) * (K s ω)ᵀ - 1).PosSemidef)
    (hK_mom : ∀ p : ℝ, 0 < p → ∃ s₀ : ℕ, ∃ C > 0, ∀ s ≥ s₀,
      Integrable (fun ω ↦ Matrix.spectralNorm (K s ω) ^ p) (μ s) ∧
        ∫ ω, Matrix.spectralNorm (K s ω) ^ p ∂(μ s) ≤ C)
    (R : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hR : ∀ᶠ (s : ℕ) in Filter.atTop, Real.exp (c * (s : ℝ)) ≤ R s)
    (D : ∀ s, Ω s → ℝ) (hD_meas : ∀ s, Measurable (D s)) (hD_nonneg : ∀ s ω, 0 ≤ D s ω) (A : ℝ)
    (hD_mom : ∀ p : ℝ, 0 < p → ∃ s₀ : ℕ, ∃ C > 0, ∀ s ≥ s₀,
      Integrable (fun ω ↦ (D s ω) ^ p) (μ s) ∧
        ∫ ω, (D s ω) ^ p ∂(μ s) ≤ C * (s : ℝ) ^ (A * p))
    (θ : ∀ s, Ω s → ℝ) (hθ_meas : ∀ s, Measurable (θ s)) (hθ_le : ∀ s ω, |θ s ω| ≤ 1) :
    Filter.Tendsto
      (fun s : ℕ ↦ (∫ ω, (inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
        gammaCoeff s / R s * haarRowNormMean (K s ω)) ^ 2 ∂(μ s)) / ((s : ℝ) / (R s) ^ 2))
      Filter.atTop (nhds 0) := by
  have hsup_lim := uniform_specialized_inverse_tail n Ω μ K hK_meas hK_ge hK_mom R c hc hR
  have hshift_lim := inverse_tail_threshold_shift n Ω μ K hK_meas hK_ge hK_mom R c hc hR
    D hD_meas hD_nonneg A hD_mom θ hθ_meas hθ_le
  obtain ⟨s₁, _, _, hK4⟩ := hK_mom 4 (by norm_num)
  obtain ⟨s₂, _, _, hD4⟩ := hD_mom 4 (by norm_num)
  obtain ⟨_, _, R₀, hR₀, hquant⟩ := specialized_inverse_tail_quantitative
  obtain ⟨s₃, _, _, hK45⟩ := hK_mom 45 (by norm_num)
  refine squeeze_zero' ?_ ?_ (by simpa using (hshift_lim.const_mul 2).add (hsup_lim.const_mul 2))
  · filter_upwards [hR, Filter.eventually_ge_atTop 1] with s hRs hs1
    have hRpos : 0 < R s := lt_of_lt_of_le (Real.exp_pos _) hRs
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_of_exp_le hc hR R₀,
      Filter.eventually_ge_atTop (max (max s₁ s₂) (max s₃ 2))] with s hRs hs_max
    have hs2 : 2 ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_max)
    have hRpos : 0 < R s := lt_of_lt_of_le (by norm_num) (hR₀.trans hRs)
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hshift_int := (inverse_tail_threshold_shift_quantitative hRpos (μ s) (K s) (D s) (θ s)
      (hK_meas s) (hD_meas s) (hθ_meas s) (hD_nonneg s) (hθ_le s)
      (hK4 s (by omega)).1 (hD4 s (by omega)).1).1
    have hsup_int := (hquant s (n s) hs2 (R s) hRs (μ s) (K s) (hK_meas s) (hK45 s (by omega)).1).1
    have hpt : ∀ ω, (inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
        gammaCoeff s / R s * haarRowNormMean (K s ω)) ^ 2 ≤
        2 * (inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
          inverseTailProb (K s ω) (R s)) ^ 2 +
        2 * (supInverseTailErr (R s) (K s ω)) ^ 2 := fun ω ↦ by
      set a := inverseTailProb (K s ω) (R s + θ s ω * D s ω) - inverseTailProb (K s ω) (R s)
      set b := inverseTailProb (K s ω) (R s) - gammaCoeff s / R s * haarRowNormMean (K s ω)
      rw [show inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
        gammaCoeff s / R s * haarRowNormMean (K s ω) = a + b by ring]
      have hb2 : b ^ 2 ≤ (supInverseTailErr (R s) (K s ω)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_le_supInverseTailErr hRpos (r := R s) ⟨by linarith, by linarith⟩ (K s ω)) 2
      nlinarith [sq_nonneg (a - b)]
    have hrhs_int := (hshift_int.const_mul 2).add (hsup_int.const_mul 2)
    have hint_lhs : Integrable (fun ω ↦ (inverseTailProb (K s ω) (R s + θ s ω * D s ω) -
        gammaCoeff s / R s * haarRowNormMean (K s ω)) ^ 2) (μ s) :=
      Integrable.mono' hrhs_int
        ((((measurable_inverseTailProb_uncurry s (n s)).comp
            ((hK_meas s).prodMk (measurable_const.add ((hθ_meas s).mul (hD_meas s))))).sub
          (measurable_const.mul ((measurable_haarRowNormMean s (n s)).comp
            (hK_meas s)))).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; exact hpt ω)
    have hint_le := integral_mono hint_lhs hrhs_int hpt
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_add (hshift_int.const_mul 2) (hsup_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hint_le
    have hdiv := div_le_div_of_nonneg_right hint_le (by positivity : 0 ≤ (s : ℝ) / (R s) ^ 2)
    rwa [add_div, mul_div_assoc, mul_div_assoc] at hdiv

end ThresholdShift

end Papers.arxiv_2609_28198
