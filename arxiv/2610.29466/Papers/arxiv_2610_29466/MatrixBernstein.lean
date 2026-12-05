module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.Hermitization

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Rectangular Matrix Bernstein Inequality

This module formalizes, under standard Lean axioms, the rectangular noncommutative Matrix Bernstein
tail inequality for averages of independent centered bounded random matrices via Girko
hermitization and the symmetric Matrix Bernstein trace-exponential MGF bound
(`arXiv:2610.29466v1`).

## Main declarations

* `Papers.arxiv_2610_29466.l2_opNorm_hermitize_eq_lambdaMax`: for every real matrix `A`, the
  largest eigenvalue `(hermitize A).lambdaMax` equals the Euclidean operator norm `‖A‖`.
* `Papers.arxiv_2610_29466.matrix_bernstein_rect_avg_norm_gt`: rectangular Matrix Bernstein
  inequality for the average of `r` independent centered bounded random `d₁ × d₂` matrices with
  summed variance proxy `r * σ_sq` and exact prefactor `d₁ + d₂`.
* `Papers.arxiv_2610_29466.bern_ineq`: specialization to per-summand variance bounds
  `‖E[X_lᵀ X_l]‖ ≤ σ_sq` and `‖E[X_l X_lᵀ]‖ ≤ σ_sq`.

## Source correspondence

* `latex_version.tex`, `\label{Bern_ineq}`:
  `Papers.arxiv_2610_29466.bern_ineq` (via
  `Papers.arxiv_2610_29466.matrix_bernstein_rect_avg_norm_gt` and
  `Papers.arxiv_2610_29466.l2_opNorm_hermitize_eq_lambdaMax`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder

private def hermCLM {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := hermitize
      map_add' := hermitize_add
      map_smul' := fun c A ↦ hermitize_real_smul c A }

private lemma sum_hermitize_eq {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ) :
    ∑ l ∈ s, hermitize (f l) = hermitize (∑ l ∈ s, f l) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hermitize_add]

private lemma sum_fromBlocks_diag {ι m n : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    ∑ l ∈ s, fromBlocks (A l) 0 0 (B l) = fromBlocks (∑ l ∈ s, A l) 0 0 (∑ l ∈ s, B l) := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

private lemma measurable_hermitize {m n : Type*} :
    Measurable (hermitize : Matrix m n ℝ → Matrix (m ⊕ n) (m ⊕ n) ℝ) := by
  rw [Matrix.measurable_iff]
  rintro (i | i) (j | j)
  · simp [hermitize_inl_inl]
  · simpa [hermitize_inl_inr] using Matrix.measurable_apply (i := i) (j := j)
  · simpa [hermitize_inr_inl] using Matrix.measurable_apply (i := j) (j := i)
  · simp [hermitize_inr_inr]

private lemma l2_opNorm_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    ‖fromBlocks A 0 0 B‖ ≤ max ‖A‖ ‖B‖ := by
  let T := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (fromBlocks A 0 0 B)
  have hnorm_sum (w : EuclideanSpace ℝ (m ⊕ n)) :
      ‖w‖ ^ 2 = ‖WithLp.toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 +
        ‖WithLp.toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun w ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hw_apply : (T w).ofLp =
      Sum.elim (A *ᵥ (w.ofLp ∘ Sum.inl)) (B *ᵥ (w.ofLp ∘ Sum.inr)) := by
    simp [T, toLpLin_apply, fromBlocks_mulVec]
  have hTw : ‖T w‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ (w.ofLp ∘ Sum.inl))‖ ^ 2 +
        ‖WithLp.toLp 2 (B *ᵥ (w.ofLp ∘ Sum.inr))‖ ^ 2 := by
    rw [hnorm_sum (T w), hw_apply]
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hu : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖u‖ ^ 2 := by
    calc ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2
        ≤ (‖A‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec u) 2
      _ = ‖A‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
  have hv : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖v‖ ^ 2 := by
    calc ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2
        ≤ (‖B‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec v) 2
      _ = ‖B‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
  calc ‖T w‖ ^ 2
      = ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 := hTw
    _ ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖u‖ ^ 2 + (max ‖A‖ ‖B‖) ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
    _ = (max ‖A‖ ‖B‖) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
    _ = (max ‖A‖ ‖B‖ * ‖w‖) ^ 2 := by rw [← hnorm_sum w, mul_pow]

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks rfl hB.isHermitian) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim,
    sumElim_dotProduct_sumElim]
  simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma posSemidef_integral {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_psd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) : (∫ ω, f ω ∂μ).PosSemidef := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hsymm : (∫ ω, f ω ∂μ).IsSymm := by
    have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
    change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
    rw [hT]
    exact integral_congr_ae (by
      filter_upwards [hf_psd] with ω hω
      exact isHermitian_iff_isSymm.mp hω.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  rw [show star v ⬝ᵥ (∫ ω, f ω ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ f ω *ᵥ v) ∂μ from
    (L.integral_comp_comm hf_int).symm]
  exact integral_nonneg_of_ae (by
    filter_upwards [hf_psd] with ω hω; exact hω.re_dotProduct_nonneg v)

private lemma aemeasurable_transpose_comp {m n Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix m n ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω ↦ (f ω)ᵀ) μ := by
  have hm : Measurable (transpose : Matrix m n ℝ → Matrix n m ℝ) := by
    rw [Matrix.measurable_iff]
    intro i j
    exact Matrix.measurable_apply
  exact hm.comp_aemeasurable hf

private lemma integrable_mul_transpose_self {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Matrix m n ℝ} (hf_m : AEMeasurable f μ)
    {γ : ℝ} (hf_b : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ γ) :
    Integrable (fun ω ↦ f ω * (f ω)ᵀ) μ := by
  have hm : AEMeasurable (fun ω ↦ f ω * (f ω)ᵀ) μ :=
    (TauCeti.measurable_matrix_mul (l := m) (m := n) (n := m) (R := ℝ)).comp_aemeasurable
      (hf_m.prodMk (aemeasurable_transpose_comp hf_m))
  refine Integrable.of_bound hm.aestronglyMeasurable (γ ^ 2) ?_
  filter_upwards [hf_b] with ω hω
  have ht : ‖(f ω)ᵀ‖ = ‖f ω‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial (f ω), l2_opNorm_conjTranspose]
  calc ‖f ω * (f ω)ᵀ‖
      ≤ ‖f ω‖ * ‖(f ω)ᵀ‖ := l2_opNorm_mul (f ω) (f ω)ᵀ
    _ = ‖f ω‖ ^ 2 := by rw [ht, sq]
    _ ≤ γ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integrable_transpose_mul_self {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Matrix m n ℝ} (hf_m : AEMeasurable f μ)
    {γ : ℝ} (hf_b : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ γ) :
    Integrable (fun ω ↦ (f ω)ᵀ * f ω) μ := by
  classical
  have hm : AEMeasurable (fun ω ↦ (f ω)ᵀ * f ω) μ :=
    (TauCeti.measurable_matrix_mul (l := n) (m := m) (n := n) (R := ℝ)).comp_aemeasurable
      ((aemeasurable_transpose_comp hf_m).prodMk hf_m)
  refine Integrable.of_bound hm.aestronglyMeasurable (γ ^ 2) ?_
  filter_upwards [hf_b] with ω hω
  have ht : ‖(f ω)ᵀ‖ = ‖f ω‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial (f ω), l2_opNorm_conjTranspose]
  calc ‖(f ω)ᵀ * f ω‖
      ≤ ‖(f ω)ᵀ‖ * ‖f ω‖ := l2_opNorm_mul (f ω)ᵀ (f ω)
    _ = ‖f ω‖ ^ 2 := by rw [ht, sq]
    _ ≤ γ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integrable_hermitize_sq {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Matrix m n ℝ} (hf_m : AEMeasurable f μ)
    {γ : ℝ} (hf_b : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ γ) :
    Integrable (fun ω ↦ hermitize (f ω) ^ 2) μ := by
  have hm : AEMeasurable (fun ω ↦ hermitize (f ω) ^ 2) μ :=
    (TauCeti.measurable_matrix_mul (l := m ⊕ n) (m := m ⊕ n) (n := m ⊕ n)
      (R := ℝ)).comp_aemeasurable
      ((measurable_hermitize.comp_aemeasurable hf_m).prodMk
        (measurable_hermitize.comp_aemeasurable hf_m)) |>.congr
      (Filter.Eventually.of_forall fun ω ↦ (sq (hermitize (f ω))).symm)
  refine Integrable.of_bound hm.aestronglyMeasurable (γ ^ 2) ?_
  filter_upwards [hf_b] with ω hω
  calc ‖hermitize (f ω) ^ 2‖
      = ‖hermitize (f ω) * hermitize (f ω)‖ := by rw [sq]
    _ ≤ ‖hermitize (f ω)‖ * ‖hermitize (f ω)‖ := l2_opNorm_mul _ _
    _ = ‖f ω‖ ^ 2 := by rw [l2_opNorm_hermitize, sq]
    _ ≤ γ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integral_hermitize_sq {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Matrix m n ℝ} (hf_m : AEMeasurable f μ)
    {γ : ℝ} (hf_b : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ γ) :
    ∫ ω, hermitize (f ω) ^ 2 ∂μ =
      fromBlocks (∫ ω, f ω * (f ω)ᵀ ∂μ) 0 0 (∫ ω, (f ω)ᵀ * f ω ∂μ) := by
  let blk₁ : Matrix m m ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ fromBlocks A 0 0 0
        map_add' := fun A B ↦ by simp [fromBlocks_add]
        map_smul' := fun c A ↦ by simp [fromBlocks_smul] }
  let blk₂ : Matrix n n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B ↦ fromBlocks 0 0 0 B
        map_add' := fun A B ↦ by simp [fromBlocks_add]
        map_smul' := fun c A ↦ by simp [fromBlocks_smul] }
  have h1 := integrable_mul_transpose_self hf_m hf_b
  have h2 := integrable_transpose_mul_self hf_m hf_b
  have hpt (ω : Ω) : hermitize (f ω) ^ 2 =
      blk₁ (f ω * (f ω)ᵀ) + blk₂ ((f ω)ᵀ * f ω) := by
    ext (i | i) (j | j) <;>
      simp [hermitize_sq, conjTranspose_eq_transpose_of_trivial, blk₁, blk₂]
  simp_rw [hpt]
  rw [integral_add (blk₁.integrable_comp h1) (blk₂.integrable_comp h2),
    blk₁.integral_comp_comm h1, blk₂.integral_comp_comm h2]
  ext (i | i) (j | j) <;> simp [blk₁, blk₂]

private lemma trace_exp_smul_eq_sum_eigenvalues {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  have hcA : (θ • A).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  simp

private lemma trace_hermitize_sq_eq_two_mul_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (hermitize A ^ 2).trace = 2 * ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [trace_hermitize_pow_two_mul_succ A 0, conjTranspose_eq_transpose_of_trivial A]
  simp only [zero_add, pow_one]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

private lemma integrable_trace_exp_smul_hermitize {d₁ d₂ r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin r → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX_meas : ∀ l, AEMeasurable (X l) μ) {γ : ℝ} (hX_bdd : ∀ l, ∀ᵐ ω ∂μ, ‖X l ω‖ ≤ γ)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (NormedSpace.exp (θ • ∑ l : Fin r, hermitize (X l ω))).trace) μ := by
  let S : Ω → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
    fun ω ↦ θ • ∑ l : Fin r, hermitize (X l ω)
  have hS_meas : AEMeasurable S μ := by
    refine AEMeasurable.const_smul ?_ θ
    exact Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
      measurable_hermitize.comp_aemeasurable (hX_meas l)
  have htr : Continuous (Matrix.trace :
      Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ → ℝ) := by
    change Continuous fun M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ ↦ ∑ i, M i i
    fun_prop
  have hexp : Continuous (NormedSpace.exp :
      Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ →
        Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) := by
    let _ : NormedAlgebra ℝ (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
      .restrictScalars ℚ ℝ (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    exact NormedSpace.exp_continuous
  refine Integrable.of_bound
    ((htr.comp hexp).measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
    (((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (θ * ((r : ℝ) * γ))) ?_
  have hbdd : ∀ᵐ ω ∂μ, ∀ l : Fin r, ‖X l ω‖ ≤ γ := ae_all_iff.mpr hX_bdd
  filter_upwards [hbdd] with ω hω
  have hS_herm : (S ω).IsHermitian := by
    have hsum : (∑ l : Fin r, hermitize (X l ω)).IsHermitian := by
      rw [sum_hermitize_eq]
      exact isHermitian_hermitize _
    rw [IsHermitian, conjTranspose_smul, star_trivial, hsum.eq]
  have hS_norm : ‖S ω‖ ≤ θ * ((r : ℝ) * γ) := by
    calc ‖S ω‖
        = θ * ‖∑ l : Fin r, hermitize (X l ω)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hθ]
      _ ≤ θ * ∑ l : Fin r, ‖hermitize (X l ω)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hθ
      _ = θ * ∑ l : Fin r, ‖X l ω‖ := by simp [l2_opNorm_hermitize]
      _ ≤ θ * ∑ _l : Fin r, γ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hω l) hθ
      _ = θ * ((r : ℝ) * γ) := by simp
  have htr_nonneg : 0 ≤ (NormedSpace.exp (S ω)).trace := by
    let _ : NormedAlgebra ℝ (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    rw [← CFC.real_exp_eq_normedSpace_exp hS_herm.isSelfAdjoint, hS_herm.trace_cfc]
    exact Finset.sum_nonneg fun i _ ↦ Real.exp_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg htr_nonneg]
  calc (NormedSpace.exp (S ω)).trace
      = ∑ i, Real.exp (hS_herm.eigenvalues i) := by
          let _ : NormedAlgebra ℝ (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
            Matrix.l2OpNormedAlgebraReal
          rw [← CFC.real_exp_eq_normedSpace_exp hS_herm.isSelfAdjoint, hS_herm.trace_cfc]
          simp
    _ ≤ ∑ _i : Fin d₁ ⊕ Fin d₂, Real.exp (θ * ((r : ℝ) * γ)) := by
          refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
          have hei : hS_herm.eigenvalues i ≤ ‖S ω‖ :=
            (isHermitian_iff_isSymm.mp hS_herm).lambdaMax_le_norm.trans'
              (hS_herm.le_lambdaMax_eigenvalues i)
          exact hei.trans hS_norm
    _ = ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (θ * ((r : ℝ) * γ)) := by
          simp [Fintype.card_sum, nsmul_eq_mul]

private lemma rect_bernstein_ae_zero_of_sum_integral_norm_le_zero {d₁ d₂ r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin r → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} (hX_meas : ∀ l, AEMeasurable (X l) μ)
    {γ : ℝ} (hX_bdd : ∀ l, ∀ᵐ ω ∂μ, ‖X l ω‖ ≤ γ)
    (hV₁ : ‖∑ l : Fin r, ∫ ω, (X l ω)ᵀ * X l ω ∂μ‖ ≤ 0)
    (hV₂ : ‖∑ l : Fin r, ∫ ω, X l ω * (X l ω)ᵀ ∂μ‖ ≤ 0) :
    ∀ l : Fin r, ∀ᵐ ω ∂μ, X l ω = 0 := by
  let S₁ : Matrix (Fin d₁) (Fin d₁) ℝ := ∑ l : Fin r, ∫ ω, X l ω * (X l ω)ᵀ ∂μ
  let S₂ : Matrix (Fin d₂) (Fin d₂) ℝ := ∑ l : Fin r, ∫ ω, (X l ω)ᵀ * X l ω ∂μ
  let V : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := fromBlocks S₁ 0 0 S₂
  have hV_norm : ‖V‖ ≤ 0 := (l2_opNorm_fromBlocks_diag S₁ S₂).trans (max_le hV₂ hV₁)
  have hV0 : V = 0 := norm_eq_zero.mp (le_antisymm hV_norm (norm_nonneg V))
  have hsum_V : ∑ l : Fin r, ∫ ω, hermitize (X l ω) ^ 2 ∂μ = V := by
    simp_rw [integral_hermitize_sq (hX_meas _) (hX_bdd _), sum_fromBlocks_diag]
    rfl
  let trCLM : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
  have hHsq_int (l : Fin r) : Integrable (fun ω ↦ hermitize (X l ω) ^ 2) μ :=
    integrable_hermitize_sq (hX_meas l) (hX_bdd l)
  have htr_l (l : Fin r) :
      ∫ ω, (hermitize (X l ω) ^ 2).trace ∂μ = (∫ ω, hermitize (X l ω) ^ 2 ∂μ).trace := by
    simpa only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      using trCLM.integral_comp_comm (hHsq_int l)
  have htr_zero : ∑ l : Fin r, ∫ ω, (hermitize (X l ω) ^ 2).trace ∂μ = 0 := by
    simp_rw [htr_l, ← trace_sum, hsum_V, hV0, trace_zero]
  have hterm_nonneg (l : Fin r) (ω : Ω) : 0 ≤ (hermitize (X l ω) ^ 2).trace := by
    rw [trace_hermitize_sq_eq_two_mul_sum_sq]
    positivity
  have hterm_zero : ∀ l ∈ (Finset.univ : Finset (Fin r)),
      ∫ ω, (hermitize (X l ω) ^ 2).trace ∂μ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      integral_nonneg (hterm_nonneg l)).mp htr_zero
  intro l
  have hae := (integral_eq_zero_iff_of_nonneg (hterm_nonneg l)
    (trCLM.integrable_comp (hHsq_int l))).mp (hterm_zero l (Finset.mem_univ l))
  filter_upwards [hae] with ω hω
  change (hermitize (X l ω) ^ 2).trace = 0 at hω
  rw [trace_hermitize_sq_eq_two_mul_sum_sq] at hω
  have hsum_sq : ∑ i : Fin d₁, ∑ j : Fin d₂, (X l ω i j) ^ 2 = 0 := by linarith
  ext i j
  have hi : ∑ j' : Fin d₂, (X l ω i j') ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq i (Finset.mem_univ i)
  have hij : (X l ω i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- The largest eigenvalue of the Girko hermitization of a real rectangular matrix equals its
Euclidean (`ℓ²`) operator norm. -/
theorem l2_opNorm_hermitize_eq_lambdaMax {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (hermitize A).lambdaMax = ‖A‖ := by
  by_cases hmn : Nonempty (m ⊕ n)
  · have hH : (hermitize A).IsHermitian := isHermitian_hermitize A
    have hneg : (-hermitize A).IsHermitian := hH.neg
    have heig : hneg.eigenvalues = hH.eigenvalues :=
      (hneg.eigenvalues_eq_eigenvalues_iff hH).mpr (charpoly_neg_hermitize A)
    have hlam_eq : (-hermitize A).lambdaMax = (hermitize A).lambdaMax := by
      obtain ⟨i, hi⟩ := hneg.exists_eigenvalues_eq_lambdaMax
      obtain ⟨j, hj⟩ := hH.exists_eigenvalues_eq_lambdaMax
      exact le_antisymm
        (hi ▸ heig ▸ hH.le_lambdaMax_eigenvalues i)
        (hj ▸ heig ▸ hneg.le_lambdaMax_eigenvalues j)
    have hsymm : (hermitize A).IsSymm := isHermitian_iff_isSymm.mp hH
    calc (hermitize A).lambdaMax
        = max (hermitize A).lambdaMax (-hermitize A).lambdaMax := by rw [hlam_eq, max_self]
      _ = ‖hermitize A‖ := hsymm.l2_opNorm_eq_max_lambdaMax.symm
      _ = ‖A‖ := l2_opNorm_hermitize A
  · have hempty : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hmn
    have hm : IsEmpty m := Function.isEmpty (Sum.inl : m → m ⊕ n)
    have hA : A = 0 := by ext i j; exact hm.elim i
    rw [lambdaMax_empty, hA, norm_zero]

private lemma matrix_bernstein_rect_avg_norm_gt_pos {d₁ d₂ r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Nonempty (Fin d₁ ⊕ Fin d₂)] {X : Fin r → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ l, AEMeasurable (X l) μ)
    (hX_mean : ∀ l, ∫ ω, X l ω ∂μ = 0) {γ σ_sq ε : ℝ}
    (hγ : 0 ≤ γ) (hσ_pos : 0 < σ_sq) (hε : 0 < ε) (hr : 0 < r)
    (hX_bdd : ∀ l, ∀ᵐ ω ∂μ, ‖X l ω‖ ≤ γ)
    (hV₁ : ‖∑ l : Fin r, ∫ ω, (X l ω)ᵀ * X l ω ∂μ‖ ≤ (r : ℝ) * σ_sq)
    (hV₂ : ‖∑ l : Fin r, ∫ ω, X l ω * (X l ω)ᵀ ∂μ‖ ≤ (r : ℝ) * σ_sq) :
    μ.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let H : Fin r → Ω → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
    fun l ω ↦ hermitize (X l ω)
  let S₁ : Matrix (Fin d₁) (Fin d₁) ℝ := ∑ l : Fin r, ∫ ω, X l ω * (X l ω)ᵀ ∂μ
  let S₂ : Matrix (Fin d₂) (Fin d₂) ℝ := ∑ l : Fin r, ∫ ω, (X l ω)ᵀ * X l ω ∂μ
  let V : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := fromBlocks S₁ 0 0 S₂
  have hsum_V : ∑ l : Fin r, ∫ ω, H l ω ^ 2 ∂μ = V := by
    simp_rw [H, integral_hermitize_sq (hX_meas _) (hX_bdd _), sum_fromBlocks_diag]
    rfl
  have hV_norm : ‖V‖ ≤ (r : ℝ) * σ_sq :=
    (l2_opNorm_fromBlocks_diag S₁ S₂).trans (max_le hV₂ hV₁)
  let denom : ℝ := σ_sq + γ * ε / 3
  have hdenom_pos : 0 < denom := by positivity
  let θ : ℝ := ε / denom
  have hθ_pos : 0 < θ := div_pos hε hdenom_pos
  have hθγ : θ * γ < 3 := by
    rw [show θ * γ = γ * ε / denom by simp only [θ]; ring, div_lt_iff₀ hdenom_pos]
    simp only [denom]
    linarith
  have hV_psd : V.PosSemidef := by
    have hS₁ : S₁.PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun l _ ↦
        posSemidef_integral (integrable_mul_transpose_self (hX_meas l) (hX_bdd l))
          (Filter.Eventually.of_forall fun ω ↦ by
            simpa only [conjTranspose_eq_transpose_of_trivial] using
              posSemidef_self_mul_conjTranspose (X l ω))
    have hS₂ : S₂.PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun l _ ↦
        posSemidef_integral (integrable_transpose_mul_self (hX_meas l) (hX_bdd l))
          (Filter.Eventually.of_forall fun ω ↦ by
            simpa only [conjTranspose_eq_transpose_of_trivial] using
              posSemidef_conjTranspose_mul_self (X l ω))
    exact posSemidef_fromBlocks_diag hS₁ hS₂
  have hX_int (l : Fin r) : Integrable (X l) μ :=
    Integrable.of_bound (hX_meas l).aestronglyMeasurable γ (hX_bdd l)
  have hmgf_sub := integral_trace_exp_sum_sub_one_le (Z := H)
    (hX_ind.comp (fun _ ↦ hermitize) (fun _ ↦ measurable_hermitize))
    (fun l ↦ measurable_hermitize.comp_aemeasurable (hX_meas l))
    (s := Finset.univ) (b := γ)
    (fun l _ ↦ Filter.Eventually.of_forall fun ω ↦
      isHermitian_iff_isSymm.mp (isHermitian_hermitize _))
    (fun l _ ↦ by
      change ∫ ω, hermitize (X l ω) ∂μ = 0
      rw [show (fun ω ↦ hermitize (X l ω)) = fun ω ↦ hermCLM (X l ω) from rfl,
        hermCLM.integral_comp_comm (hX_int l), hX_mean l, map_zero])
    (fun l _ ↦ by
      filter_upwards [hX_bdd l] with ω hω
      simpa only [H, l2_opNorm_hermitize] using hω)
    hsum_V.le hθ_pos.le hθγ
  let g : ℝ := θ ^ 2 / (2 * (1 - θ * γ / 3))
  have hg_nonneg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
  have hcard_sum : (Fintype.card (Fin d₁ ⊕ Fin d₂) : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by
    simp [Fintype.card_sum]
  have htr_one : (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ).trace =
      (d₁ : ℝ) + (d₂ : ℝ) := by
    simp [Fintype.card_sum]
  have hexp_g_nonneg : 0 ≤ Real.exp (g * ‖V‖) - 1 := by
    rw [sub_nonneg]
    exact Real.one_le_exp (mul_nonneg hg_nonneg (norm_nonneg V))
  have hmgf_rhs : V.intrinsicDim * (Real.exp (g * ‖V‖) - 1) ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * (Real.exp (g * ((r : ℝ) * σ_sq)) - 1) := by
    calc V.intrinsicDim * (Real.exp (g * ‖V‖) - 1)
        ≤ (Fintype.card (Fin d₁ ⊕ Fin d₂) : ℝ) * (Real.exp (g * ‖V‖) - 1) :=
            mul_le_mul_of_nonneg_right hV_psd.intrinsicDim_le_card hexp_g_nonneg
      _ = ((d₁ : ℝ) + (d₂ : ℝ)) * (Real.exp (g * ‖V‖) - 1) := by rw [hcard_sum]
      _ ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * (Real.exp (g * ((r : ℝ) * σ_sq)) - 1) := by
            refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by positivity)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV_norm hg_nonneg)
  have hint_exp := integrable_trace_exp_smul_hermitize hX_meas hX_bdd θ hθ_pos.le
  have hint_sub : ∫ ω, (NormedSpace.exp (θ • ∑ l : Fin r, H l ω) - 1).trace ∂μ =
      (∫ ω, (NormedSpace.exp (θ • ∑ l : Fin r, H l ω)).trace ∂μ) -
        ((d₁ : ℝ) + (d₂ : ℝ)) := by
    simp_rw [trace_sub, htr_one]
    rw [integral_sub hint_exp (integrable_const _), integral_const, probReal_univ, one_smul]
  have hmgf : ∫ ω, (NormedSpace.exp (θ • ∑ l : Fin r, H l ω)).trace ∂μ ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (g * ((r : ℝ) * σ_sq)) := by
    have hcomb := (hint_sub ▸ hmgf_sub.trans (hV_psd.trace_exp_smul_sub_one_le g)).trans
      hmgf_rhs
    linarith
  have hHsum_herm (ω : Ω) : (∑ l : Fin r, H l ω).IsHermitian := by
    rw [show ∑ l : Fin r, H l ω = hermitize (∑ l : Fin r, X l ω) from
      sum_hermitize_eq Finset.univ (fun l ↦ X l ω)]
    exact isHermitian_hermitize _
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ (NormedSpace.exp (θ • ∑ l : Fin r, H l ω)).trace := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [trace_exp_smul_eq_sum_eigenvalues (hHsum_herm ω) θ]
    exact Finset.sum_nonneg fun i _ ↦ Real.exp_nonneg _
  have hsub : {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ⊆
      {ω | Real.exp (θ * ((r : ℝ) * ε)) ≤
        (NormedSpace.exp (θ • ∑ l : Fin r, H l ω)).trace} := by
    intro ω hω
    dsimp only [mem_ofPred_eq] at hω ⊢
    have hnorm_sum : (r : ℝ) * ε < ‖∑ l : Fin r, X l ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hω
      exact (lt_inv_mul_iff₀ hr_pos).mp hω
    have hlam : (r : ℝ) * ε ≤ (∑ l : Fin r, H l ω).lambdaMax := by
      rw [show ∑ l : Fin r, H l ω = hermitize (∑ l : Fin r, X l ω) from
        sum_hermitize_eq Finset.univ (fun l ↦ X l ω), l2_opNorm_hermitize_eq_lambdaMax]
      exact hnorm_sum.le
    obtain ⟨i₀, hi₀⟩ := (hHsum_herm ω).exists_eigenvalues_eq_lambdaMax
    rw [trace_exp_smul_eq_sum_eigenvalues (hHsum_herm ω) θ]
    calc Real.exp (θ * ((r : ℝ) * ε))
        ≤ Real.exp (θ * (hHsum_herm ω).eigenvalues i₀) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ_pos.le)
      _ ≤ ∑ i, Real.exp (θ * (hHsum_herm ω).eigenvalues i) :=
            Finset.single_le_sum (f := fun i ↦ Real.exp (θ * (hHsum_herm ω).eigenvalues i))
              (fun i _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint_exp
    (Real.exp (θ * ((r : ℝ) * ε)))
  have hprob_mul : Real.exp (θ * ((r : ℝ) * ε)) *
      μ.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (g * ((r : ℝ) * σ_sq)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
      (hmarkov.trans hmgf)
  have hdiv := (le_div_iff₀' (Real.exp_pos (θ * ((r : ℝ) * ε)))).mpr hprob_mul
  have hexp_alg : g * ((r : ℝ) * σ_sq) - θ * ((r : ℝ) * ε) =
      -(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3) := by
    have h1sub : 1 - θ * γ / 3 = σ_sq / denom := by
      simp only [θ, denom]
      field_simp [hdenom_pos.ne']
      ring
    simp only [g]
    rw [h1sub]
    simp only [θ, denom]
    field_simp [hdenom_pos.ne', hσ_pos.ne']
    ring
  calc μ.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖}
      ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (g * ((r : ℝ) * σ_sq)) /
          Real.exp (θ * ((r : ℝ) * ε)) := hdiv
    _ = ((d₁ : ℝ) + (d₂ : ℝ)) *
          Real.exp (g * ((r : ℝ) * σ_sq) - θ * ((r : ℝ) * ε)) := by
        rw [mul_div_assoc, ← Real.exp_sub]
    _ = ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3)) := by
        rw [hexp_alg]

/-- **Rectangular Matrix Bernstein inequality** for averages of `r` independent centered bounded
`d₁ × d₂` real random matrices `X l` satisfying `‖X l ω‖ ≤ γ` a.e. and summed variance bounds
`‖∑ l, E[(X l)ᵀ * X l]‖ ≤ r * σ_sq` and `‖∑ l, E[X l * (X l)ᵀ]‖ ≤ r * σ_sq`. -/
theorem matrix_bernstein_rect_avg_norm_gt {d₁ d₂ r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin r → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ l, AEMeasurable (X l) μ)
    (hX_mean : ∀ l, ∫ ω, X l ω ∂μ = 0) {γ σ_sq ε : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ_sq) (hε : 0 < ε)
    (hX_bdd : ∀ l, ∀ᵐ ω ∂μ, ‖X l ω‖ ≤ γ)
    (hV₁ : ‖∑ l : Fin r, ∫ ω, (X l ω)ᵀ * X l ω ∂μ‖ ≤ (r : ℝ) * σ_sq)
    (hV₂ : ‖∑ l : Fin r, ∫ ω, X l ω * (X l ω)ᵀ ∂μ‖ ≤ (r : ℝ) * σ_sq) :
    μ.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3)) := by
  have hrhs_nonneg :
      0 ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3)) := by
    positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [show {ω : Ω | ε < ‖((0 : ℕ) : ℝ)⁻¹ • ∑ l : Fin 0, X l ω‖} = ∅ by
      ext ω; simp [not_lt.mpr hε.le], measureReal_empty]
    exact hrhs_nonneg
  by_cases hdim : Nonempty (Fin d₁ ⊕ Fin d₂)
  · have hnonempty : Nonempty (Fin d₁ ⊕ Fin d₂) := hdim
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · rw [mul_zero] at hV₁ hV₂
      have hX_ae_zero := rect_bernstein_ae_zero_of_sum_integral_norm_le_zero
        hX_meas hX_bdd hV₁ hV₂
      have hall : ∀ᵐ ω ∂μ, ¬ (ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖) := by
        filter_upwards [ae_all_iff.mpr hX_ae_zero] with ω hω
        simp [hω, not_lt.mpr hε.le]
      have hmeas0 : μ {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} = 0 :=
        measure_mono_null (fun ω hω ↦ not_not.mpr hω) (ae_iff.mp hall)
      rw [Measure.real, hmeas0, ENNReal.toReal_zero]
      exact hrhs_nonneg
    · exact matrix_bernstein_rect_avg_norm_gt_pos hX_ind hX_meas hX_mean hγ hσ_pos hε hr
        hX_bdd hV₁ hV₂
  · have hempty : IsEmpty (Fin d₁ ⊕ Fin d₂) := not_nonempty_iff.mp hdim
    have hd₁ : IsEmpty (Fin d₁) := Function.isEmpty (Sum.inl : Fin d₁ → Fin d₁ ⊕ Fin d₂)
    have hX0 : ∀ ω, ∑ l : Fin r, X l ω = 0 := fun ω ↦ by
      ext i j
      exact hd₁.elim i
    rw [show {ω : Ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} = ∅ by
      ext ω; simp [hX0 ω, not_lt.mpr hε.le], measureReal_empty]
    exact hrhs_nonneg

/-- **Noncommutative rectangular Matrix Bernstein inequality**: for `r` independent centered
random `d₁ × d₂` real matrices `X l` with `‖X l ω‖ ≤ γ` a.e. and
`max ‖E[(X l)ᵀ * X l]‖ ‖E[X l * (X l)ᵀ]‖ ≤ σ_sq` for every `l`, and any `ε > 0`,
`Pr[‖r⁻¹ • ∑ l, X l‖ > ε] ≤ (d₁ + d₂) * exp (-(r * ε ^ 2 / 2) / (σ_sq + γ * ε / 3))`. -/
theorem bern_ineq {d₁ d₂ r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin r → Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ l, AEMeasurable (X l) μ)
    (hX_mean : ∀ l, ∫ ω, X l ω ∂μ = 0) {γ σ_sq ε : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ_sq) (hε : 0 < ε)
    (hX_bdd : ∀ l, ∀ᵐ ω ∂μ, ‖X l ω‖ ≤ γ)
    (hV₁ : ∀ l, ‖∫ ω, (X l ω)ᵀ * X l ω ∂μ‖ ≤ σ_sq)
    (hV₂ : ∀ l, ‖∫ ω, X l ω * (X l ω)ᵀ ∂μ‖ ≤ σ_sq) :
    μ.real {ω | ε < ‖(r : ℝ)⁻¹ • ∑ l : Fin r, X l ω‖} ≤
      ((d₁ : ℝ) + (d₂ : ℝ)) * Real.exp (-(r : ℝ) * ε ^ 2 / 2 / (σ_sq + γ * ε / 3)) :=
  matrix_bernstein_rect_avg_norm_gt hX_ind hX_meas hX_mean hγ hσ hε hX_bdd
    ((norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun l _ ↦ hV₁ l).trans_eq (by simp)))
    ((norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun l _ ↦ hV₂ l).trans_eq (by simp)))

end Papers.arxiv_2610_29466

end

