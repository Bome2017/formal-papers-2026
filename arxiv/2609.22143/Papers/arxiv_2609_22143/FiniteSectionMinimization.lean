module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afjal Chowdhury, James Chen, Alan Edelman,
   "Using Composition Operators to Linearize LLM Semantic Transformations", arXiv:2609.22143
   (v1), https://arxiv.org/abs/2609.22143. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Finite Section Least-Squares Minimization Derivation

Formalization of Section 3.2 (`sec:fs-cco`, `eq:linear_approx`) and Appendix A (`sec:minimiser`,
`alg:sections`) of Chowdhury, Chen, and Edelman (`arXiv:2609.22143v1`) under standard Lean
axioms.

Given a deterministic map `L : X → Y` between prompt and response spaces, feature dictionaries
`Φ : X → EuclideanSpace ℝ N` and `Ψ : Y → EuclideanSpace ℝ M`, and an input distribution
`ρ : Measure X`, the finite section matrix `K : Matrix N M ℝ` linearly approximates
`Kᵀ Φ(x) ≈ Ψ(L x)` (`eq:linear_approx`). We formalize:
- The population residual risk `∫ x, ‖Ψ (L x) - Kᵀ.toEuclideanLin (Φ x)‖ ^ 2 ∂ρ` and its
  equivalence to the worst-case unit-sphere directional residual supremum
  (Appendix A, Eqs. 375–379).
- Invariance of the normal-equation minimizers `(popGram ρ Φ) * K = (popCross ρ Φ (Ψ ∘ L))ᵀ`
  when replacing the Euclidean unit sphere `‖a‖ = 1` by the weighted sphere
  `‖D.toEuclideanLin a‖ = 1` for any invertible matrix `D : Matrix M M ℝ`
  (Appendix A, `sec:minimiser`).
- The empirical data matrices `X = dataMatrix x Φ` and `Y = responseDataMatrix y Ψ`, the
  identification of the empirical-measure Bochner integral with the scaled Frobenius residual
  `(n : ℝ)⁻¹ * ‖X * K - Y‖ ^ 2` and `Matrix.empiricalMatrixRisk` (Appendix A, Eq. 386),
  optimality of Algorithm 1 (`alg:sections`, `K := X.pinv * Y`) via Moore–Penrose least squares,
  full-column-rank uniqueness `K = G⁻¹ * A`, and the inner-product entry formulas for `G` and `A`
  (Appendix A, Eq. 428).
-/

public section

open Filter Finset MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2609_22143

/-! ### Population Residual Risk and Directional Supremum Equivalence -/

section PopulationRisk

/-- Population squared `ℓ²`-residual risk `∫ x, ‖Ψ (L x) - Kᵀ Φ(x)‖² dρ(x)` for the linear
approximation `Kᵀ Φ(x) ≈ Ψ(L x)` (`eq:linear_approx`, Appendix A Eq. 379). -/
noncomputable def populationResidualRisk {X Y : Type*} [MeasurableSpace X] (ρ : Measure X)
    {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (K : Matrix N M ℝ) : ℝ :=
  ∫ x, ‖Ψ (L x) - Kᵀ.toEuclideanLin (Φ x)‖ ^ 2 ∂ρ

/-- Definitional unfolding of `populationResidualRisk`. -/
theorem populationResidualRisk_def {X Y : Type*} [MeasurableSpace X] (ρ : Measure X)
    {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (K : Matrix N M ℝ) :
    populationResidualRisk ρ Φ Ψ L K =
      ∫ x, ‖Ψ (L x) - Kᵀ.toEuclideanLin (Φ x)‖ ^ 2 ∂ρ := by
  simp [populationResidualRisk]

/-- `populationResidualRisk` is always nonnegative. -/
theorem populationResidualRisk_nonneg {X Y : Type*} [MeasurableSpace X] (ρ : Measure X)
    {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (K : Matrix N M ℝ) :
    0 ≤ populationResidualRisk ρ Φ Ψ L K :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact bridge between `populationResidualRisk` (parameterized by `K : Matrix N M ℝ`) and
`ProbabilityTheory.popMatrixRisk` (parameterized by `Kᵀ : Matrix M N ℝ`). -/
theorem populationResidualRisk_eq_popMatrixRisk {X Y : Type*} [MeasurableSpace X] (ρ : Measure X)
    {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (K : Matrix N M ℝ) :
    populationResidualRisk ρ Φ Ψ L K = ProbabilityTheory.popMatrixRisk ρ Φ (Ψ ∘ L) Kᵀ := by
  rw [populationResidualRisk_def, ProbabilityTheory.popMatrixRisk_def]
  rfl

/-- For any vector `r : EuclideanSpace ℝ M`, the supremum of `⟪r, a⟫²` over the Euclidean unit
sphere `{a | ‖a‖ = 1}` equals `‖r‖²` (Appendix A, Eqs. 375–379). -/
theorem sup_sq_inner_unitSphere_eq_norm_sq {M : Type*} [Fintype M] (r : EuclideanSpace ℝ M) :
    sSup { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖a‖ = 1 ∧ ⟪r, a⟫_ℝ ^ 2 = y } = ‖r‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty M with _ | hM
  · have hr0 : r = 0 := Subsingleton.elim _ _
    have hemp : { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖a‖ = 1 ∧ ⟪r, a⟫_ℝ ^ 2 = y } = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, ha, _⟩
      have ha0 : a = 0 := Subsingleton.elim _ _
      simp [ha0] at ha
    rw [hemp, Real.sSup_empty, hr0, norm_zero, sq, mul_zero]
  · obtain ⟨i₀⟩ := hM
    set S : Set ℝ := { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖a‖ = 1 ∧ ⟪r, a⟫_ℝ ^ 2 = y }
    have hbdd : ∀ y ∈ S, y ≤ ‖r‖ ^ 2 := by
      rintro y ⟨a, ha, rfl⟩
      have hcs : |⟪r, a⟫_ℝ| ≤ ‖r‖ := by
        simpa [ha] using abs_real_inner_le_norm r a
      calc
        ⟪r, a⟫_ℝ ^ 2 = |⟪r, a⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ ‖r‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hne : S.Nonempty := by
      refine ⟨⟪r, PiLp.single 2 i₀ (1 : ℝ)⟫_ℝ ^ 2, PiLp.single 2 i₀ (1 : ℝ), ?_, rfl⟩
      rw [PiLp.norm_single]
      simp
    refine le_antisymm (csSup_le hne hbdd) ?_
    by_cases hr : r = 0
    · subst hr
      rw [norm_zero, sq, mul_zero]
      obtain ⟨y, hy⟩ := hne
      rcases hy with ⟨a, ha, rfl⟩
      simpa using le_csSup ⟨‖(0 : EuclideanSpace ℝ M)‖ ^ 2, hbdd⟩ ⟨a, ha, rfl⟩
    · have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      let a : EuclideanSpace ℝ M := ‖r‖⁻¹ • r
      have ha_norm : ‖a‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le), inv_mul_cancel₀ hrpos.ne']
      have ha_val : ⟪r, a⟫_ℝ ^ 2 = ‖r‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, sq]
        field_simp [hrpos.ne']
      exact le_csSup ⟨‖r‖ ^ 2, hbdd⟩ ⟨a, ha_norm, ha_val⟩

/-- Equivalence between `populationResidualRisk` and the integrated worst-case directional
residual `∫ x, sSup { ⟪Ψ (L x) - Kᵀ Φ(x), a⟫² | ‖a‖ = 1 } dρ(x)` (Appendix A, Eqs. 375–379). -/
theorem populationResidualRisk_eq_integral_sup {X Y : Type*} [MeasurableSpace X] (ρ : Measure X)
    {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (K : Matrix N M ℝ) :
    populationResidualRisk ρ Φ Ψ L K =
      ∫ x, sSup { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖a‖ = 1 ∧
        ⟪Ψ (L x) - Kᵀ.toEuclideanLin (Φ x), a⟫_ℝ ^ 2 = y } ∂ρ := by
  simp_rw [populationResidualRisk_def, sup_sq_inner_unitSphere_eq_norm_sq]

end PopulationRisk

/-! ### Invariance of Normal-Equation Minimizers Under Matrix Weighting `‖D a‖ = 1` -/

section WeightedInvariance

private lemma inner_toEuclideanLin_left {M : Type*} [Fintype M] [DecidableEq M]
    (B : Matrix M M ℝ) (u v : EuclideanSpace ℝ M) :
    ⟪u, B.toEuclideanLin v⟫_ℝ = ⟪Bᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuclideanLin_inv_mul_self {M : Type*} [Fintype M] [DecidableEq M]
    {D : Matrix M M ℝ} (hD : IsUnit D) (a : EuclideanSpace ℝ M) :
    D⁻¹.toEuclideanLin (D.toEuclideanLin a) = a := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul D hdet]
  ext i
  simp

private lemma toEuclideanLin_mul_inv_self {M : Type*} [Fintype M] [DecidableEq M]
    {D : Matrix M M ℝ} (hD : IsUnit D) (b : EuclideanSpace ℝ M) :
    D.toEuclideanLin (D⁻¹.toEuclideanLin b) = b := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv D hdet]
  ext i
  simp

private lemma norm_toEuclideanLin_le_frob_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Matrix.frobenius_norm_sq_eq_sum_sq,
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, show (A.toEuclideanLin x) i = ∑ j, A i j * x j by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  simpa [Real.norm_eq_abs, sq_abs] using
    sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

private lemma norm_toEuclideanLin_sq_expand {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ i, ∑ j, ∑ l, (A i j * A i l) * (x j * x l) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, show (A.toEuclideanLin x) i = ∑ j, A i j * x j by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct], sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_expand {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ∑ i, ∑ j, A i j * (y i * x j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (A.toEuclideanLin x) i = ∑ j, A i j * x j by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct], RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_sum_pair {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {ρ : Measure Ω} {f : α → β → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) ρ) :
    ∫ ω, ∑ i, ∑ j, f i j ω ∂ρ = ∑ i, ∑ j, ∫ ω, f i j ω ∂ρ := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hf i j

private lemma popMatrixRisk_eq_trace_of_integrable {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {ρ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Y : Ω → EuclideanSpace ℝ m}
    (hXX : ∀ j l, Integrable (fun ω ↦ X ω j * X ω l) ρ)
    (hYX : ∀ i j, Integrable (fun ω ↦ Y ω i * X ω j) ρ)
    (hYY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ρ) (K : Matrix m n ℝ) :
    ProbabilityTheory.popMatrixRisk ρ X Y K =
      ProbabilityTheory.popEnergy ρ Y - 2 * (Kᵀ * ProbabilityTheory.popCross ρ X Y).trace +
        (K * ProbabilityTheory.popGram ρ X * Kᵀ).trace := by
  have hi_eq : (fun ω ↦ ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) =
      fun ω ↦ ∑ i, ∑ j, K i j * (Y ω i * X ω j) :=
    funext fun _ ↦ inner_toEuclideanLin_expand ..
  have hKX2_eq : (fun ω ↦ ‖K.toEuclideanLin (X ω)‖ ^ 2) =
      fun ω ↦ ∑ i, ∑ l, ∑ j, (K i j * K i l) * (X ω j * X ω l) :=
    funext fun _ ↦ by
      rw [norm_toEuclideanLin_sq_expand]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hinner : Integrable (fun ω ↦ ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) ρ := by
    rw [hi_eq]
    exact integrable_finsetSum (Finset.univ : Finset m) fun _ _ ↦
      integrable_finsetSum (Finset.univ : Finset n) fun _ _ ↦ (hYX _ _).const_mul _
  have hKX2 : Integrable (fun ω ↦ ‖K.toEuclideanLin (X ω)‖ ^ 2) ρ := by
    rw [hKX2_eq]
    exact integrable_finsetSum (Finset.univ : Finset m) fun _ _ ↦
      integrable_finsetSum (Finset.univ : Finset n) fun _ _ ↦
        integrable_finsetSum (Finset.univ : Finset n) fun _ _ ↦ (hXX _ _).const_mul _
  have hC : ∫ ω, ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ ∂ρ =
      (Kᵀ * ProbabilityTheory.popCross ρ X Y).trace := by
    have htr : (Kᵀ * ProbabilityTheory.popCross ρ X Y).trace =
        ⟪K, ProbabilityTheory.popCross ρ X Y⟫_ℝ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.frobenius_inner_eq_trace_conjTranspose_mul K
          (ProbabilityTheory.popCross ρ X Y)).symm
    rw [htr, Matrix.frobenius_real_inner_eq_sum_mul, hi_eq,
      integral_sum_pair fun i j ↦ (hYX i j).const_mul (K i j)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [integral_const_mul, ProbabilityTheory.popCross_apply]
  have hG : ∫ ω, ‖K.toEuclideanLin (X ω)‖ ^ 2 ∂ρ =
      (K * ProbabilityTheory.popGram ρ X * Kᵀ).trace := by
    rw [hKX2_eq, integral_finsetSum (Finset.univ : Finset m) fun i _ ↦
      integrable_finsetSum (Finset.univ : Finset n) fun l _ ↦
        integrable_finsetSum (Finset.univ : Finset n) fun j _ ↦ (hXX j l).const_mul _]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ProbabilityTheory.popGram_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_pair fun l j ↦ (hXX j l).const_mul (K i j * K i l)]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [integral_const_mul]
    ring
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) ρ :=
    hYY.sub (hinner.const_mul 2)
  rw [ProbabilityTheory.popMatrixRisk_def,
    show (fun ω ↦ ‖Y ω - K.toEuclideanLin (X ω)‖ ^ 2) = fun ω ↦
      (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, K.toEuclideanLin (X ω)⟫_ℝ) + ‖K.toEuclideanLin (X ω)‖ ^ 2 from
    funext fun _ ↦ norm_sub_sq_real .., integral_add hsub hKX2,
    integral_sub hYY (hinner.const_mul 2), integral_const_mul,
    ← ProbabilityTheory.popEnergy_def, hC, hG]

private lemma popMatrixRisk_add_of_integrable {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {ρ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Y : Ω → EuclideanSpace ℝ m}
    (hXX : ∀ j l, Integrable (fun ω ↦ X ω j * X ω l) ρ)
    (hYX : ∀ i j, Integrable (fun ω ↦ Y ω i * X ω j) ρ)
    (hYY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ρ) (K Δ : Matrix m n ℝ) :
    ProbabilityTheory.popMatrixRisk ρ X Y (K + Δ) =
      ProbabilityTheory.popMatrixRisk ρ X Y K +
        2 * ⟪K * ProbabilityTheory.popGram ρ X - ProbabilityTheory.popCross ρ X Y, Δ⟫_ℝ +
        (Δ * ProbabilityTheory.popGram ρ X * Δᵀ).trace := by
  have hGt : (ProbabilityTheory.popGram ρ X)ᵀ = ProbabilityTheory.popGram ρ X := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (ProbabilityTheory.isHermitian_popGram ρ X).eq
  have hquad :
      (-2 * ((K + Δ)ᵀ * ProbabilityTheory.popCross ρ X Y).trace +
        ((K + Δ) * ProbabilityTheory.popGram ρ X * (K + Δ)ᵀ).trace) =
      (-2 * (Kᵀ * ProbabilityTheory.popCross ρ X Y).trace +
        (K * ProbabilityTheory.popGram ρ X * Kᵀ).trace) +
        2 * ⟪K * ProbabilityTheory.popGram ρ X - ProbabilityTheory.popCross ρ X Y, Δ⟫_ℝ +
        (Δ * ProbabilityTheory.popGram ρ X * Δᵀ).trace := by
    have htr1 : ⟪K * ProbabilityTheory.popGram ρ X, Δ⟫_ℝ =
        (Δ * ProbabilityTheory.popGram ρ X * Kᵀ).trace := by
      have h0 : ⟪K * ProbabilityTheory.popGram ρ X, Δ⟫_ℝ =
          ((K * ProbabilityTheory.popGram ρ X)ᵀ * Δ).trace := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.frobenius_inner_eq_trace_conjTranspose_mul (K * ProbabilityTheory.popGram ρ X) Δ
      rw [h0, Matrix.transpose_mul, hGt, Matrix.mul_assoc,
        Matrix.trace_mul_comm (ProbabilityTheory.popGram ρ X), Matrix.mul_assoc,
        Matrix.trace_mul_comm Kᵀ]
    have htr2 : ⟪ProbabilityTheory.popCross ρ X Y, Δ⟫_ℝ =
        ((ProbabilityTheory.popCross ρ X Y)ᵀ * Δ).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul (ProbabilityTheory.popCross ρ X Y) Δ
    have hcross : (K * ProbabilityTheory.popGram ρ X * Δᵀ).trace =
        (Δ * ProbabilityTheory.popGram ρ X * Kᵀ).trace :=
      (Matrix.trace_transpose _).symm.trans (by
        simp [Matrix.transpose_mul, hGt, Matrix.mul_assoc])
    have hC : ((ProbabilityTheory.popCross ρ X Y)ᵀ * Δ).trace =
        (Δᵀ * ProbabilityTheory.popCross ρ X Y).trace :=
      (Matrix.trace_transpose _).symm.trans (by simp [Matrix.transpose_mul])
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      inner_sub_left, htr1, htr2, hC, hcross]
    ring
  rw [popMatrixRisk_eq_trace_of_integrable hXX hYX hYY,
    popMatrixRisk_eq_trace_of_integrable hXX hYX hYY]
  linarith

private lemma popMatrixRisk_isMinOn_iff_normal_of_integrable {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {ρ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {Y : Ω → EuclideanSpace ℝ m}
    (hXX : ∀ j l, Integrable (fun ω ↦ X ω j * X ω l) ρ)
    (hYX : ∀ i j, Integrable (fun ω ↦ Y ω i * X ω j) ρ)
    (hYY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ρ) (K : Matrix m n ℝ) :
    IsMinOn (ProbabilityTheory.popMatrixRisk ρ X Y) Set.univ K ↔
      K * ProbabilityTheory.popGram ρ X = ProbabilityTheory.popCross ρ X Y := by
  have htr_nonneg : ∀ Δ : Matrix m n ℝ, 0 ≤ (Δ * ProbabilityTheory.popGram ρ X * Δᵀ).trace := by
    intro Δ
    let Z : Ω → EuclideanSpace ℝ m := fun _ ↦ 0
    have h0 : ProbabilityTheory.popMatrixRisk ρ X Z Δ =
        (Δ * ProbabilityTheory.popGram ρ X * Δᵀ).trace := by
      have h0X : ∀ i j, Integrable (fun ω ↦ Z ω i * X ω j) ρ := fun _ _ ↦ by simp [Z]
      have h0Y : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ρ := by simp [Z]
      have hc0 : ProbabilityTheory.popCross ρ X Z = 0 := by
        ext i j; simp [ProbabilityTheory.popCross_apply, Z]
      have he0 : ProbabilityTheory.popEnergy ρ Z = 0 := by
        simp [ProbabilityTheory.popEnergy_def, Z]
      rw [popMatrixRisk_eq_trace_of_integrable hXX h0X h0Y, he0, hc0]
      simp
    rw [← h0]
    exact ProbabilityTheory.popMatrixRisk_nonneg ρ X Z Δ
  refine ⟨fun hmin ↦ ?_, fun heq K' _ ↦ ?_⟩
  · by_contra hne
    set R := K * ProbabilityTheory.popGram ρ X - ProbabilityTheory.popCross ρ X Y
    have hR_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    set T : ℝ := (R * ProbabilityTheory.popGram ρ X * Rᵀ).trace
    have hT : 0 ≤ T := htr_nonneg R
    set t : ℝ := ‖R‖ ^ 2 / (T + 1)
    have ht_pos : 0 < t := div_pos hR_pos (by linarith)
    have hle := hmin (Set.mem_univ (K + (-t) • R))
    change ProbabilityTheory.popMatrixRisk ρ X Y K ≤
      ProbabilityTheory.popMatrixRisk ρ X Y (K + (-t) • R) at hle
    rw [popMatrixRisk_add_of_integrable hXX hYX hYY] at hle
    have hlin : ⟪R, (-t) • R⟫_ℝ = -t * ‖R‖ ^ 2 := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq]
    have hquad : ((-t) • R * ProbabilityTheory.popGram ρ X * ((-t) • R)ᵀ).trace = t ^ 2 * T := by
      simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, T]
      ring
    change ProbabilityTheory.popMatrixRisk ρ X Y K ≤
      ProbabilityTheory.popMatrixRisk ρ X Y K + 2 * ⟪R, (-t) • R⟫_ℝ +
        ((-t) • R * ProbabilityTheory.popGram ρ X * ((-t) • R)ᵀ).trace at hle
    rw [hlin, hquad] at hle
    have hle' : ProbabilityTheory.popMatrixRisk ρ X Y K + 0 ≤
        ProbabilityTheory.popMatrixRisk ρ X Y K + (2 * (-t * ‖R‖ ^ 2) + t ^ 2 * T) := by
      simpa [add_assoc] using hle
    have hnonneg : 0 ≤ t * (-2 * ‖R‖ ^ 2 + t * T) := by
      linarith [le_of_add_le_add_left hle']
    have hneg_factor : -2 * ‖R‖ ^ 2 + t * T < 0 := by
      have htT : t * T ≤ ‖R‖ ^ 2 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    exact not_le.mpr (mul_neg_of_pos_of_neg ht_pos hneg_factor) hnonneg
  · change ProbabilityTheory.popMatrixRisk ρ X Y K ≤ ProbabilityTheory.popMatrixRisk ρ X Y K'
    rw [← add_sub_cancel K K', popMatrixRisk_add_of_integrable hXX hYX hYY, sub_eq_zero.mpr heq,
      inner_zero_left]
    linarith [htr_nonneg (K' - K)]

/-- `D`-weighted population residual risk `∫ x, sSup { ⟪r_K(x), a⟫² | ‖D a‖ = 1 } dρ(x)`
(Appendix A, `sec:minimiser`). -/
noncomputable def weightedPopulationResidualRisk {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    (D : Matrix M M ℝ) (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M)
    (L : X → Y) (K : Matrix N M ℝ) : ℝ :=
  ∫ x, sSup { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖D.toEuclideanLin a‖ = 1 ∧
    ⟪Ψ (L x) - Kᵀ.toEuclideanLin (Φ x), a⟫_ℝ ^ 2 = y } ∂ρ

/-- Definitional unfolding of `weightedPopulationResidualRisk`. -/
theorem weightedPopulationResidualRisk_def {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    (D : Matrix M M ℝ) (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M)
    (L : X → Y) (K : Matrix N M ℝ) :
    weightedPopulationResidualRisk ρ D Φ Ψ L K =
      ∫ x, sSup { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖D.toEuclideanLin a‖ = 1 ∧
        ⟪Ψ (L x) - Kᵀ.toEuclideanLin (Φ x), a⟫_ℝ ^ 2 = y } ∂ρ := by
  simp [weightedPopulationResidualRisk]

/-- For `D = 1`, `weightedPopulationResidualRisk` coincides with `populationResidualRisk`. -/
@[simp]
theorem weightedPopulationResidualRisk_one {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M)
    (L : X → Y) (K : Matrix N M ℝ) :
    weightedPopulationResidualRisk ρ (1 : Matrix M M ℝ) Φ Ψ L K =
      populationResidualRisk ρ Φ Ψ L K := by
  have hone : ∀ a : EuclideanSpace ℝ M, (1 : Matrix M M ℝ).toEuclideanLin a = a := fun a ↦ by
    ext i; simp
  rw [weightedPopulationResidualRisk_def, populationResidualRisk_eq_integral_sup]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hset :
      { y : ℝ | ∃ a : EuclideanSpace ℝ M,
        ‖(1 : Matrix M M ℝ).toEuclideanLin a‖ = 1 ∧
          ⟪Ψ (L x) - Kᵀ.toEuclideanLin (Φ x), a⟫_ℝ ^ 2 = y } =
      { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖a‖ = 1 ∧
        ⟪Ψ (L x) - Kᵀ.toEuclideanLin (Φ x), a⟫_ℝ ^ 2 = y } := by
    ext y
    simp only [Set.mem_ofPred_eq, hone]
  rw [hset]

/-- For any invertible weighting matrix `D : Matrix M M ℝ`, the `D`-weighted residual risk equals
the unweighted residual risk for the transformed features `y ↦ (D⁻¹)ᵀ (Ψ y)` and parameter
`K * D⁻¹`. -/
theorem weightedPopulationResidualRisk_eq_populationResidualRisk_mul {X Y : Type*}
    [MeasurableSpace X] (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq N] [DecidableEq M] {D : Matrix M M ℝ} (hD : IsUnit D)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y)
    (K : Matrix N M ℝ) :
    weightedPopulationResidualRisk ρ D Φ Ψ L K =
      populationResidualRisk ρ Φ (fun y ↦ (D⁻¹)ᵀ.toEuclideanLin (Ψ y)) L (K * D⁻¹) := by
  rw [weightedPopulationResidualRisk_def, populationResidualRisk_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  set r : EuclideanSpace ℝ M := Ψ (L x) - Kᵀ.toEuclideanLin (Φ x)
  have hset :
      { y : ℝ | ∃ a : EuclideanSpace ℝ M, ‖D.toEuclideanLin a‖ = 1 ∧ ⟪r, a⟫_ℝ ^ 2 = y } =
      { y : ℝ | ∃ b : EuclideanSpace ℝ M, ‖b‖ = 1 ∧
        ⟪(D⁻¹)ᵀ.toEuclideanLin r, b⟫_ℝ ^ 2 = y } := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨D.toEuclideanLin a, ha, ?_⟩
      rw [← inner_toEuclideanLin_left, toEuclideanLin_inv_mul_self hD]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨D⁻¹.toEuclideanLin b, ?_, ?_⟩
      · rwa [toEuclideanLin_mul_inv_self hD]
      · rw [inner_toEuclideanLin_left]
  have hlin : (D⁻¹)ᵀ.toEuclideanLin r =
      (D⁻¹)ᵀ.toEuclideanLin (Ψ (L x)) - (K * D⁻¹)ᵀ.toEuclideanLin (Φ x) := by
    dsimp [r]
    rw [map_sub, Matrix.transpose_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hset, sup_sq_inner_unitSphere_eq_norm_sq, hlin]

/-- **Invariance of the normal equations under positive-definite / invertible weighting `D`**
(Appendix A, `sec:minimiser`, line 373): for any invertible `D : Matrix M M ℝ`, `K : Matrix N M ℝ`
minimizes the `D`-weighted residual risk over `Set.univ` if and only if `K` satisfies the
unweighted normal equations `(ProbabilityTheory.popGram ρ Φ) * K =
(ProbabilityTheory.popCross ρ Φ (Ψ ∘ L))ᵀ`, independent of `D`. -/
theorem weighted_normal_equations_invariant {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    {D : Matrix M M ℝ} (hD : IsUnit D) (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y)
    (hΨ_meas : AEStronglyMeasurable (Ψ ∘ L) ρ)
    (hΦΦ : ∀ j l, Integrable (fun x ↦ Φ x j * Φ x l) ρ)
    (hΨΦ : ∀ i j, Integrable (fun x ↦ Ψ (L x) i * Φ x j) ρ)
    (hΨΨ : Integrable (fun x ↦ ‖Ψ (L x)‖ ^ 2) ρ) (K : Matrix N M ℝ) :
    IsMinOn (weightedPopulationResidualRisk ρ D Φ Ψ L) Set.univ K ↔
      (ProbabilityTheory.popGram ρ Φ) * K = (ProbabilityTheory.popCross ρ Φ (Ψ ∘ L))ᵀ := by
  let W : Matrix M M ℝ := (D⁻¹)ᵀ
  let ΨW : Y → EuclideanSpace ℝ M := fun y ↦ W.toEuclideanLin (Ψ y)
  have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hW_inv_left : Dᵀ * W = 1 := by
    dsimp [W]
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul D hdetD, Matrix.transpose_one]
  have hW_inv_right : W * Dᵀ = 1 := by
    dsimp [W]
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv D hdetD, Matrix.transpose_one]
  have hYWΦ : ∀ i j, Integrable (fun x ↦ (ΨW ∘ L) x i * Φ x j) ρ := by
    intro i j
    have heq : (fun x ↦ (ΨW ∘ L) x i * Φ x j) =
        fun x ↦ ∑ m, W i m * (Ψ (L x) m * Φ x j) := by
      ext x
      simp only [Function.comp_apply, ΨW, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum (Finset.univ : Finset M) fun m _ ↦ (hΨΦ m j).const_mul (W i m)
  have hYW2 : Integrable (fun x ↦ ‖(ΨW ∘ L) x‖ ^ 2) ρ := by
    have hcont : Continuous fun v : EuclideanSpace ℝ M ↦ ‖W.toEuclideanLin v‖ ^ 2 :=
      ((W.toEuclideanLin.continuous_of_finiteDimensional).norm).pow 2
    refine (hΨΨ.const_mul (‖W‖ ^ 2)).mono'
      ((hcont.aestronglyMeasurable).comp_aemeasurable hΨ_meas.aemeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Function.comp_apply]
    calc
      ‖ΨW (L x)‖ ^ 2 ≤ (‖W‖ * ‖Ψ (L x)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_frob_mul W (Ψ (L x))) 2
      _ = ‖W‖ ^ 2 * ‖Ψ (L x)‖ ^ 2 := by ring
  have hobj : weightedPopulationResidualRisk ρ D Φ Ψ L =
      fun K' ↦ ProbabilityTheory.popMatrixRisk ρ Φ (ΨW ∘ L) (W * K'ᵀ) := by
    ext K'
    rw [weightedPopulationResidualRisk_eq_populationResidualRisk_mul ρ hD,
      populationResidualRisk_def, ProbabilityTheory.popMatrixRisk_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [ΨW, W]
    rw [Matrix.transpose_mul]
  have hmin_iff : IsMinOn (weightedPopulationResidualRisk ρ D Φ Ψ L) Set.univ K ↔
      IsMinOn (ProbabilityTheory.popMatrixRisk ρ Φ (ΨW ∘ L)) Set.univ (W * Kᵀ) := by
    rw [hobj]
    refine ⟨fun h K_reg _ ↦ ?_, fun h K' _ ↦ h (Set.mem_univ (W * K'ᵀ))⟩
    have hK' : W * (K_regᵀ * D)ᵀ = K_reg := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hW_inv_right, Matrix.one_mul,
        Matrix.transpose_transpose]
    have hle := h (Set.mem_univ (K_regᵀ * D))
    change ProbabilityTheory.popMatrixRisk ρ Φ (ΨW ∘ L) (W * Kᵀ) ≤
      ProbabilityTheory.popMatrixRisk ρ Φ (ΨW ∘ L) (W * (K_regᵀ * D)ᵀ) at hle
    rwa [hK'] at hle
  have hcrossW : ProbabilityTheory.popCross ρ Φ (ΨW ∘ L) =
      W * ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by
    ext i j
    rw [ProbabilityTheory.popCross_apply, Matrix.mul_apply]
    have heq : (fun x ↦ (ΨW ∘ L) x i * Φ x j) =
        fun x ↦ ∑ m, W i m * (Ψ (L x) m * Φ x j) := by
      ext x
      simp only [Function.comp_apply, ΨW, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [heq, integral_finsetSum (Finset.univ : Finset M) fun m _ ↦ (hΨΦ m j).const_mul (W i m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, ProbabilityTheory.popCross_apply]
    rfl
  have hGt : (ProbabilityTheory.popGram ρ Φ)ᵀ = ProbabilityTheory.popGram ρ Φ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (ProbabilityTheory.isHermitian_popGram ρ Φ).eq
  rw [hmin_iff, popMatrixRisk_isMinOn_iff_normal_of_integrable (Y := ΨW ∘ L) hΦΦ hYWΦ hYW2
    (W * Kᵀ), hcrossW, Matrix.mul_assoc]
  constructor
  · intro heq
    have hmul : Kᵀ * ProbabilityTheory.popGram ρ Φ = ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by
      calc
        Kᵀ * ProbabilityTheory.popGram ρ Φ =
            (Dᵀ * W) * (Kᵀ * ProbabilityTheory.popGram ρ Φ) := by rw [hW_inv_left, Matrix.one_mul]
        _ = Dᵀ * (W * (Kᵀ * ProbabilityTheory.popGram ρ Φ)) := by rw [Matrix.mul_assoc]
        _ = Dᵀ * (W * ProbabilityTheory.popCross ρ Φ (Ψ ∘ L)) := by rw [heq]
        _ = (Dᵀ * W) * ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by rw [← Matrix.mul_assoc]
        _ = ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by rw [hW_inv_left, Matrix.one_mul]
    calc
      ProbabilityTheory.popGram ρ Φ * K = (ProbabilityTheory.popGram ρ Φ)ᵀ * K := by rw [hGt]
      _ = (Kᵀ * ProbabilityTheory.popGram ρ Φ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (ProbabilityTheory.popCross ρ Φ (Ψ ∘ L))ᵀ := by rw [hmul]
  · intro heq
    have hmul : Kᵀ * ProbabilityTheory.popGram ρ Φ = ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by
      calc
        Kᵀ * ProbabilityTheory.popGram ρ Φ = Kᵀ * (ProbabilityTheory.popGram ρ Φ)ᵀ := by
          rw [hGt]
        _ = (ProbabilityTheory.popGram ρ Φ * K)ᵀ := by rw [Matrix.transpose_mul]
        _ = ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by rw [heq, Matrix.transpose_transpose]
    rw [hmul]

/-- Characterization of global minimizers of the unweighted `populationResidualRisk` via the
population normal equations `(popGram ρ Φ) * K = (popCross ρ Φ (Ψ ∘ L))ᵀ`. -/
theorem populationResidualRisk_isMinOn_iff_normal_equations {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N]
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y)
    (hΦΦ : ∀ j l, Integrable (fun x ↦ Φ x j * Φ x l) ρ)
    (hΨΦ : ∀ i j, Integrable (fun x ↦ Ψ (L x) i * Φ x j) ρ)
    (hΨΨ : Integrable (fun x ↦ ‖Ψ (L x)‖ ^ 2) ρ) (K : Matrix N M ℝ) :
    IsMinOn (populationResidualRisk ρ Φ Ψ L) Set.univ K ↔
      (ProbabilityTheory.popGram ρ Φ) * K = (ProbabilityTheory.popCross ρ Φ (Ψ ∘ L))ᵀ := by
  have hGt : (ProbabilityTheory.popGram ρ Φ)ᵀ = ProbabilityTheory.popGram ρ Φ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (ProbabilityTheory.isHermitian_popGram ρ Φ).eq
  rw [show populationResidualRisk ρ Φ Ψ L = fun K' ↦
        ProbabilityTheory.popMatrixRisk ρ Φ (Ψ ∘ L) K'ᵀ from
      funext fun K' ↦ populationResidualRisk_eq_popMatrixRisk ρ Φ Ψ L K']
  have hmin : IsMinOn (fun K' : Matrix N M ℝ ↦ ProbabilityTheory.popMatrixRisk ρ Φ (Ψ ∘ L) K'ᵀ)
      Set.univ K ↔ IsMinOn (ProbabilityTheory.popMatrixRisk ρ Φ (Ψ ∘ L)) Set.univ Kᵀ :=
    ⟨fun h K_reg _ ↦ by simpa using h (Set.mem_univ K_regᵀ), fun h K' _ ↦ h (Set.mem_univ K'ᵀ)⟩
  rw [hmin, popMatrixRisk_isMinOn_iff_normal_of_integrable (Y := Ψ ∘ L) hΦΦ hΨΦ hΨΨ Kᵀ]
  constructor
  · intro heq
    calc
      ProbabilityTheory.popGram ρ Φ * K = (ProbabilityTheory.popGram ρ Φ)ᵀ * K := by rw [hGt]
      _ = (Kᵀ * ProbabilityTheory.popGram ρ Φ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (ProbabilityTheory.popCross ρ Φ (Ψ ∘ L))ᵀ := by rw [heq]
  · intro heq
    calc
      Kᵀ * ProbabilityTheory.popGram ρ Φ = Kᵀ * (ProbabilityTheory.popGram ρ Φ)ᵀ := by rw [hGt]
      _ = (ProbabilityTheory.popGram ρ Φ * K)ᵀ := by rw [Matrix.transpose_mul]
      _ = ProbabilityTheory.popCross ρ Φ (Ψ ∘ L) := by rw [heq, Matrix.transpose_transpose]

/-- Direct corollary of `weighted_normal_equations_invariant`: for any invertible matrix
`D : Matrix M M ℝ`, `K` minimizes the `D`-weighted residual risk if and only if `K` minimizes
the unweighted `populationResidualRisk`. -/
theorem weightedPopulationResidualRisk_isMinOn_iff_unweighted {X Y : Type*} [MeasurableSpace X]
    (ρ : Measure X) {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    {D : Matrix M M ℝ} (hD : IsUnit D) (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y)
    (hΨ_meas : AEStronglyMeasurable (Ψ ∘ L) ρ)
    (hΦΦ : ∀ j l, Integrable (fun x ↦ Φ x j * Φ x l) ρ)
    (hΨΦ : ∀ i j, Integrable (fun x ↦ Ψ (L x) i * Φ x j) ρ)
    (hΨΨ : Integrable (fun x ↦ ‖Ψ (L x)‖ ^ 2) ρ) (K : Matrix N M ℝ) :
    IsMinOn (weightedPopulationResidualRisk ρ D Φ Ψ L) Set.univ K ↔
      IsMinOn (populationResidualRisk ρ Φ Ψ L) Set.univ K := by
  rw [weighted_normal_equations_invariant ρ hD Φ Ψ L hΨ_meas hΦΦ hΨΦ hΨΨ K,
    populationResidualRisk_isMinOn_iff_normal_equations ρ Φ Ψ L hΦΦ hΨΦ hΨΨ K]

end WeightedInvariance

/-! ### Empirical Data Matrices, Algorithm 1, and Least-Squares Optimality -/

section EmpiricalDerivation

/-- Prompt feature data matrix `X : Matrix n N ℝ` with rows `Φ(x_i)ᵀ` (Appendix A, Eq. 397). -/
def dataMatrix {X : Type*} {n N : Type*} (x : n → X) (Φ : X → EuclideanSpace ℝ N) :
    Matrix n N ℝ :=
  Matrix.of fun i j ↦ Φ (x i) j

/-- Definitional unfolding of `dataMatrix`. -/
theorem dataMatrix_def {X : Type*} {n N : Type*} (x : n → X) (Φ : X → EuclideanSpace ℝ N) :
    dataMatrix x Φ = Matrix.of fun i j ↦ Φ (x i) j := by
  simp [dataMatrix]

/-- Entry evaluation for `dataMatrix`. -/
@[simp]
theorem dataMatrix_apply {X : Type*} {n N : Type*} (x : n → X) (Φ : X → EuclideanSpace ℝ N)
    (i : n) (j : N) :
    dataMatrix x Φ i j = Φ (x i) j := by
  simp [dataMatrix]

/-- Response feature data matrix `Y : Matrix n M ℝ` with rows `Ψ(y_i)ᵀ` (Appendix A, Eq. 410). -/
def responseDataMatrix {Y : Type*} {n M : Type*} (y : n → Y) (Ψ : Y → EuclideanSpace ℝ M) :
    Matrix n M ℝ :=
  Matrix.of fun i j ↦ Ψ (y i) j

/-- Definitional unfolding of `responseDataMatrix`. -/
theorem responseDataMatrix_def {Y : Type*} {n M : Type*} (y : n → Y)
    (Ψ : Y → EuclideanSpace ℝ M) :
    responseDataMatrix y Ψ = Matrix.of fun i j ↦ Ψ (y i) j := by
  simp [responseDataMatrix]

/-- Entry evaluation for `responseDataMatrix`. -/
@[simp]
theorem responseDataMatrix_apply {Y : Type*} {n M : Type*} (y : n → Y)
    (Ψ : Y → EuclideanSpace ℝ M) (i : n) (j : M) :
    responseDataMatrix y Ψ i j = Ψ (y i) j := by
  simp [responseDataMatrix]

/-- Algorithm 1 (`alg:sections`, line 445) finite section estimator `K := X.pinv * Y`. -/
noncomputable def empiricalSectionAlg1 {X Y : Type*} {n N M : Type*} [Fintype n] [Fintype N]
    (x : n → X) (y : n → Y) (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) :
    Matrix N M ℝ :=
  (dataMatrix x Φ).pinv * responseDataMatrix y Ψ

/-- Definitional unfolding of `empiricalSectionAlg1`. -/
theorem empiricalSectionAlg1_def {X Y : Type*} {n N M : Type*} [Fintype n] [Fintype N]
    (x : n → X) (y : n → Y) (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) :
    empiricalSectionAlg1 x y Φ Ψ = (dataMatrix x Φ).pinv * responseDataMatrix y Ψ := by
  simp [empiricalSectionAlg1]

/-- Exact equality between the scaled Frobenius residual `(n : ℝ)⁻¹ * ‖X * K - Y‖²` and
`Matrix.empiricalMatrixRisk` (Appendix A, Eq. 386). -/
theorem frobenius_residual_eq_empiricalMatrixRisk {X Y : Type*} {n : ℕ} {N M : Type*}
    [Fintype N] [Fintype M] [DecidableEq N] (x : Fin n → X) (y : Fin n → Y)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) (K : Matrix N M ℝ) :
    (n : ℝ)⁻¹ * ‖dataMatrix x Φ * K - responseDataMatrix y Ψ‖ ^ 2 =
      Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) Kᵀ := by
  rw [Matrix.empiricalMatrixRisk_def, Matrix.frobenius_norm_sq_eq_sum_sq]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : (dataMatrix x Φ * K - responseDataMatrix y Ψ) i j =
      -((Ψ (y i) - Kᵀ.toEuclideanLin (Φ (x i))) j) := by
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, mul_comm]
  rw [hentry, neg_sq, Real.norm_eq_abs, sq_abs]

/-- **Empirical-measure residual integral identity** (Appendix A, Eq. 386): integrating the
squared residual against `ρ_hat = n⁻¹ ∑ i, δ_{x_i}` yields `(n : ℝ)⁻¹ * ‖X * K - Y‖²` and
coincides with `Matrix.empiricalMatrixRisk`. -/
theorem empirical_measure_integral_residual_eq_frobenius {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (_hn : 0 < n) {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq N] (x : Fin n → X) (y : Fin n → Y) (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (hy : y = L ∘ x) (K : Matrix N M ℝ) :
    let ρ_hat : Measure X := ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (x i)
    populationResidualRisk ρ_hat Φ Ψ L K =
      (n : ℝ)⁻¹ * ‖dataMatrix x Φ * K - responseDataMatrix y Ψ‖ ^ 2 ∧
    populationResidualRisk ρ_hat Φ Ψ L K =
      Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) Kᵀ := by
  intro ρ_hat
  have hint : populationResidualRisk ρ_hat Φ Ψ L K =
      Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) Kᵀ := by
    rw [populationResidualRisk_def, Matrix.empiricalMatrixRisk_def]
    dsimp [ρ_hat]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_dirac]
    have hyi : y i = L (x i) := congrFun hy i
    rw [hyi]
  exact ⟨hint.trans (frobenius_residual_eq_empiricalMatrixRisk x y Φ Ψ K).symm, hint⟩

private lemma empGram_eq_smul_transpose_mul {X : Type*} {n : ℕ} {N : Type*}
    (x : Fin n → X) (Φ : X → EuclideanSpace ℝ N) :
    Matrix.empGram (fun i ↦ Φ (x i)) = (n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ) := by
  ext j l
  simp [Matrix.empGram_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

private lemma empCross_eq_smul_transpose_mul {X Y : Type*} {n : ℕ} {N M : Type*}
    (x : Fin n → X) (y : Fin n → Y)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) :
    Matrix.empCross (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) =
      (n : ℝ)⁻¹ • ((responseDataMatrix y Ψ)ᵀ * dataMatrix x Φ) := by
  ext m j
  simp [Matrix.empCross_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

/-- Exact bridge between `(empiricalSectionAlg1 x y Φ Ψ)ᵀ` and `Matrix.moorePenroseLeastSquares`
via `Matrix.eq_covariancePseudoInverse_of_penrose` when `0 < n`. -/
theorem transpose_empiricalSectionAlg1_eq_moorePenroseLeastSquares {X Y : Type*} {n : ℕ}
    (hn : 0 < n) {N M : Type*} [Fintype N] [DecidableEq N]
    (x : Fin n → X) (y : Fin n → Y) (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) :
    (empiricalSectionAlg1 x y Φ Ψ)ᵀ =
      Matrix.moorePenroseLeastSquares (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set Xmat : Matrix (Fin n) N ℝ := dataMatrix x Φ
  set G : Matrix N N ℝ := Matrix.empGram (fun i ↦ Φ (x i))
  set H : Matrix N N ℝ := (n : ℝ) • (Xmat.pinv * Xmat.pinvᵀ)
  have hG : G = (n : ℝ)⁻¹ • (Xmatᵀ * Xmat) := empGram_eq_smul_transpose_mul x Φ
  have hXXp_symm : (Xmat * Xmat.pinv)ᵀ = Xmat * Xmat.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv Xmat).eq
  have hXpX_symm : (Xmat.pinv * Xmat)ᵀ = Xmat.pinv * Xmat := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul Xmat).eq
  have hGH : G * H = Xmat.pinv * Xmat := by
    calc
      G * H = ((n : ℝ)⁻¹ • (Xmatᵀ * Xmat)) * ((n : ℝ) • (Xmat.pinv * Xmat.pinvᵀ)) := by
        rw [hG]
      _ = ((n : ℝ)⁻¹ * (n : ℝ)) • ((Xmatᵀ * Xmat) * (Xmat.pinv * Xmat.pinvᵀ)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = Xmatᵀ * (Xmat * Xmat.pinv) * Xmat.pinvᵀ := by
        rw [inv_mul_cancel₀ hnne, one_smul]
        simp only [Matrix.mul_assoc]
      _ = Xmatᵀ * (Xmat * Xmat.pinv)ᵀ * Xmat.pinvᵀ := by rw [hXXp_symm]
      _ = (Xmat.pinv * (Xmat * Xmat.pinv) * Xmat)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Xmat.pinv * Xmat)ᵀ := by
        rw [← Matrix.mul_assoc Xmat.pinv, Matrix.pinv_mul_self_mul_pinv]
      _ = Xmat.pinv * Xmat := hXpX_symm
  have hHG : H * G = Xmat.pinv * Xmat := by
    calc
      H * G = ((n : ℝ) • (Xmat.pinv * Xmat.pinvᵀ)) * ((n : ℝ)⁻¹ • (Xmatᵀ * Xmat)) := by
        rw [hG]
      _ = ((n : ℝ) * (n : ℝ)⁻¹) • ((Xmat.pinv * Xmat.pinvᵀ) * (Xmatᵀ * Xmat)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = Xmat.pinv * (Xmat * Xmat.pinv)ᵀ * Xmat := by
        rw [mul_inv_cancel₀ hnne, one_smul]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Xmat.pinv * (Xmat * Xmat.pinv) * Xmat := by rw [hXXp_symm]
      _ = Xmat.pinv * Xmat := by
        rw [← Matrix.mul_assoc Xmat.pinv, Matrix.pinv_mul_self_mul_pinv]
  have h1 : G * H * G = G := by
    rw [hGH, hG, Matrix.mul_smul]
    refine congrArg ((n : ℝ)⁻¹ • ·) ?_
    calc
      (Xmat.pinv * Xmat) * (Xmatᵀ * Xmat) = (Xmat.pinv * Xmat)ᵀ * (Xmatᵀ * Xmat) := by
        rw [hXpX_symm]
      _ = (Xmat * (Xmat.pinv * Xmat))ᵀ * Xmat := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Xmat * Xmat.pinv * Xmat)ᵀ * Xmat := by rw [Matrix.mul_assoc]
      _ = Xmatᵀ * Xmat := by rw [Matrix.mul_pinv_mul_self]
  have h2 : H * G * H = H := by
    rw [hHG]
    dsimp [H]
    rw [Matrix.mul_smul]
    refine congrArg ((n : ℝ) • ·) ?_
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have h3 : (G * H).IsHermitian := by
    rw [hGH]
    exact Matrix.isHermitian_pinv_mul Xmat
  have h4 : (H * G).IsHermitian := by
    rw [hHG]
    exact Matrix.isHermitian_pinv_mul Xmat
  have hGp : H = G.covariancePseudoInverse :=
    Matrix.eq_covariancePseudoInverse_of_penrose (Matrix.posSemidef_empGram _) h1 h2 h3 h4
  rw [empiricalSectionAlg1_def, Matrix.transpose_mul, Matrix.moorePenroseLeastSquares_def,
    ← hGp, empCross_eq_smul_transpose_mul]
  dsimp [H]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnne, one_smul]
  have hstep : Xmat * (Xmat.pinv * Xmat.pinvᵀ) = Xmat.pinvᵀ := by
    rw [← Matrix.mul_assoc, ← hXXp_symm, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]
  change (responseDataMatrix y Ψ)ᵀ * Xmat.pinvᵀ =
    ((responseDataMatrix y Ψ)ᵀ * Xmat) * (Xmat.pinv * Xmat.pinvᵀ)
  rw [Matrix.mul_assoc, hstep]

/-- **Global least-squares optimality of Algorithm 1 (`alg:sections`)** (Eq. 390):
`empiricalSectionAlg1 x y Φ Ψ` minimizes `K' ↦ ‖dataMatrix x Φ * K' - responseDataMatrix y Ψ‖ ^ 2`
over all `K' : Matrix N M ℝ`. -/
theorem empiricalSectionAlg1_isMinOn {X Y : Type*} {n : ℕ} {N M : Type*}
    [Fintype N] [Fintype M] (x : Fin n → X) (y : Fin n → Y)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) :
    IsMinOn (fun K' : Matrix N M ℝ ↦ ‖dataMatrix x Φ * K' - responseDataMatrix y Ψ‖ ^ 2)
      Set.univ (empiricalSectionAlg1 x y Φ Ψ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro K' _
    have h0 : ∀ K : Matrix N M ℝ, ‖dataMatrix x Φ * K - responseDataMatrix y Ψ‖ ^ 2 = 0 := by
      intro K
      rw [Matrix.frobenius_norm_sq_eq_sum_sq]
      simp
    simp only [Set.mem_ofPred_eq, h0, le_refl]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmin_mp := Matrix.isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares
      (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i))
    rw [← transpose_empiricalSectionAlg1_eq_moorePenroseLeastSquares hn] at hmin_mp
    intro K' _
    have hle := hmin_mp (Set.mem_univ K'ᵀ)
    change Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i))
      (empiricalSectionAlg1 x y Φ Ψ)ᵀ ≤
      Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) K'ᵀ at hle
    rw [← frobenius_residual_eq_empiricalMatrixRisk,
      ← frobenius_residual_eq_empiricalMatrixRisk] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hnpos)

/-- When `0 < n` and the data matrix `dataMatrix x Φ` has full column rank
(`Function.Injective (dataMatrix x Φ).mulVec`), the empirical Gram matrix
`G = (n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ)` is symmetric positive definite. -/
theorem posDef_empiricalGram_of_mulVec_injective {X : Type*} {n : ℕ} (hn : 0 < n) {N : Type*}
    [Fintype N] (x : Fin n → X) (Φ : X → EuclideanSpace ℝ N)
    (hX : Function.Injective (dataMatrix x Φ).mulVec) :
    ((n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ)).PosDef := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set Xmat : Matrix (Fin n) N ℝ := dataMatrix x Φ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [← empGram_eq_smul_transpose_mul]
    exact Matrix.isHermitian_empGram _
  · have hXv : Xmat *ᵥ v ≠ 0 := by
      intro h0
      exact hv (hX (h0.trans (Matrix.mulVec_zero Xmat).symm))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXv
    have hsum_pos : 0 < ∑ i : Fin n, ((Xmat *ᵥ v) i) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hquad : v ⬝ᵥ (((n : ℝ)⁻¹ • (Xmatᵀ * Xmat)) *ᵥ v) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((Xmat *ᵥ v) i) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [star_trivial, hquad]
    exact mul_pos (inv_pos.mpr hnpos) hsum_pos

/-- **Full-column-rank closed form and uniqueness of the empirical least-squares minimizer**
(Section 3.2 Eq. 264, Appendix A Eq. 390): when `0 < n` and `dataMatrix x Φ` has full column
rank, `G = (n : ℝ)⁻¹ • (Xᵀ * X)` is positive definite and invertible, `empiricalSectionAlg1 x y Φ Ψ`
equals `G⁻¹ * A` where `A = (n : ℝ)⁻¹ • (Xᵀ * Y)`, and `G⁻¹ * A` is the unique global minimizer
of `K' ↦ ‖X * K' - Y‖ ^ 2`. -/
theorem empiricalSectionAlg1_eq_inv_gram_mul_cross_and_unique {X Y : Type*} {n : ℕ} (hn : 0 < n)
    {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] (x : Fin n → X) (y : Fin n → Y)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M)
    (hX : Function.Injective (dataMatrix x Φ).mulVec) :
    let G : Matrix N N ℝ := (n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ)
    let A : Matrix N M ℝ := (n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * responseDataMatrix y Ψ)
    G.PosDef ∧ IsUnit G ∧
      empiricalSectionAlg1 x y Φ Ψ = G⁻¹ * A ∧
      ∀ K : Matrix N M ℝ,
        IsMinOn (fun K' : Matrix N M ℝ ↦ ‖dataMatrix x Φ * K' - responseDataMatrix y Ψ‖ ^ 2)
          Set.univ K ↔ K = G⁻¹ * A := by
  intro G A
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hG_posDef : G.PosDef := posDef_empiricalGram_of_mulVec_injective hn x Φ hX
  have hG_unit : IsUnit G := hG_posDef.isUnit
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
  set B : Matrix N N ℝ := (dataMatrix x Φ)ᵀ * dataMatrix x Φ
  have hB_inv : B⁻¹ = (n : ℝ)⁻¹ • G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      B * ((n : ℝ)⁻¹ • G⁻¹) = ((n : ℝ)⁻¹ • B) * G⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = G * G⁻¹ := rfl
      _ = 1 := Matrix.mul_nonsing_inv G hG_det
  have hAlg : empiricalSectionAlg1 x y Φ Ψ = G⁻¹ * A := by
    rw [empiricalSectionAlg1_def, Matrix.pinv_eq_of_mulVec_injective hX]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    change (B⁻¹ * (dataMatrix x Φ)ᵀ) * responseDataMatrix y Ψ = G⁻¹ * A
    rw [hB_inv]
    dsimp [A]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  refine ⟨hG_posDef, hG_unit, hAlg, fun K ↦ ?_⟩
  have hmin_iff :
      IsMinOn (fun K' : Matrix N M ℝ ↦ ‖dataMatrix x Φ * K' - responseDataMatrix y Ψ‖ ^ 2)
        Set.univ K ↔
      IsMinOn (Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i))) Set.univ Kᵀ := by
    constructor
    · intro h K_reg _
      have hle := h (Set.mem_univ K_regᵀ)
      change ‖dataMatrix x Φ * K - responseDataMatrix y Ψ‖ ^ 2 ≤
        ‖dataMatrix x Φ * K_regᵀ - responseDataMatrix y Ψ‖ ^ 2 at hle
      change Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) Kᵀ ≤
        Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) K_reg
      rw [← Matrix.transpose_transpose K_reg,
        ← frobenius_residual_eq_empiricalMatrixRisk x y Φ Ψ K,
        ← frobenius_residual_eq_empiricalMatrixRisk x y Φ Ψ K_regᵀ]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
    · intro h K' _
      have hle := h (Set.mem_univ K'ᵀ)
      change Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) Kᵀ ≤
        Matrix.empiricalMatrixRisk (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) K'ᵀ at hle
      rw [← frobenius_residual_eq_empiricalMatrixRisk,
        ← frobenius_residual_eq_empiricalMatrixRisk] at hle
      exact le_of_mul_le_mul_left hle (inv_pos.mpr hnpos)
  have hGt : Gᵀ = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG_posDef.isHermitian.eq
  have hAt : (Matrix.empCross (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)))ᵀ = A := by
    rw [empCross_eq_smul_transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hmin_iff, Matrix.isMinOn_empiricalMatrixRisk_univ_iff, empGram_eq_smul_transpose_mul]
  change Kᵀ * G = Matrix.empCross (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) ↔ K = G⁻¹ * A
  constructor
  · intro heq
    have hGK : G * K = A := by
      calc
        G * K = Gᵀ * K := by rw [hGt]
        _ = (Kᵀ * G)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = A := by rw [heq, hAt]
    calc
      K = (G⁻¹ * G) * K := by rw [Matrix.nonsing_inv_mul G hG_det, Matrix.one_mul]
      _ = G⁻¹ * (G * K) := by rw [Matrix.mul_assoc]
      _ = G⁻¹ * A := by rw [hGK]
  · intro hK
    have hGK : G * K = A := by
      rw [hK, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul]
    calc
      Kᵀ * G = Kᵀ * Gᵀ := by rw [hGt]
      _ = (G * K)ᵀ := by rw [Matrix.transpose_mul]
      _ = Matrix.empCross (fun i ↦ Φ (x i)) (fun i ↦ Ψ (y i)) := by
        rw [hGK, ← hAt, Matrix.transpose_transpose]

/-- **Empirical Gram and cross-covariance entry formulas** (Appendix A, Eq. 428):
`G_{jk} = n⁻¹ ∑ i, Φ(x_i)_j Φ(x_i)_k` and `A_{jk} = n⁻¹ ∑ i, Φ(x_i)_j Ψ(y_i)_k`. -/
theorem empirical_gram_and_cross_eq_inner {X Y : Type*} {n : ℕ} {N M : Type*}
    (x : Fin n → X) (y : Fin n → Y) (Φ : X → EuclideanSpace ℝ N)
    (Ψ : Y → EuclideanSpace ℝ M) (j : N) (k : M) (l : N) :
    ((n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ)) j l =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (x i) j * Φ (x i) l ∧
    ((n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * responseDataMatrix y Ψ)) j k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (x i) j * Ψ (y i) k := by
  refine ⟨?_, ?_⟩ <;> simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

/-- Interpretation of the empirical Gram and cross-covariance matrix entries as `L²(ρ_hat)` inner
products `⟨φ_j, φ_l⟩_{ρ_hat}` and `⟨φ_j, C_L ψ_k⟩_{ρ_hat}` (Appendix A, Eq. 428). -/
theorem empirical_gram_and_cross_eq_integral {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {N M : Type*} (x : Fin n → X) (y : Fin n → Y)
    (Φ : X → EuclideanSpace ℝ N) (Ψ : Y → EuclideanSpace ℝ M) (L : X → Y) (hy : y = L ∘ x)
    (j : N) (k : M) (l : N) :
    let ρ_hat : Measure X := ((n : ℝ≥0∞)⁻¹) • ∑ i : Fin n, Measure.dirac (x i)
    ((n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * dataMatrix x Φ)) j l =
      ∫ z, Φ z j * Φ z l ∂ρ_hat ∧
    ((n : ℝ)⁻¹ • ((dataMatrix x Φ)ᵀ * responseDataMatrix y Ψ)) j k =
      ∫ z, Φ z j * Ψ (L z) k ∂ρ_hat := by
  intro ρ_hat
  obtain ⟨hG, hA⟩ := empirical_gram_and_cross_eq_inner x y Φ Ψ j k l
  refine ⟨hG.trans ?_, hA.trans ?_⟩
  · dsimp [ρ_hat]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    simp_rw [integral_dirac]
  · dsimp [ρ_hat]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_dirac, congrFun hy i, Function.comp_apply]

end EmpiricalDerivation

end Papers.arxiv_2609_22143
