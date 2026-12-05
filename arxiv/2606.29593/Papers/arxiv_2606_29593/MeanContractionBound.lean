module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29593.MainResult
public import Papers.arxiv_2606_29593.DiscreteParseval

/-!
# Mean-Contraction Markov Operator Drift Bound

This module establishes the `2 / (T + 1)` operator-norm drift bound for the symmetric Markov
operator `Φ(X) = 𝔼[B X B]` under the mean-contraction assumption `𝔼[B^2] ≤ 𝔼[B]` and square-norm
integrability `𝔼[‖B‖^2] < ∞`, without assuming pointwise contraction `0 ≤ B ≤ 1`.
-/

public section

open Filter Function MeasureTheory Metric Matrix ProbabilityTheory Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29593

variable {n Ω : Type*}

/-! ### 3. `L^2` Integrability & Markov Operator Representations -/

private theorem measurable_matrix_mul {α : Type*} [MeasurableSpace α] [Fintype n]
    {f g : α → Matrix n n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) := by
  rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ hf.eval_matrix.mul hg.eval_matrix

private theorem measurable_matrix_transpose {α : Type*} [MeasurableSpace α]
    {f : α → Matrix n n ℝ} (hf : Measurable f) : Measurable (fun x ↦ (f x)ᵀ) := by
  rw [Matrix.measurable_iff]; intro i j; exact hf.eval_matrix

private theorem norm_transpose_eq [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, norm_star]

private theorem norm_matrix_one_le {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial (Matrix n n 𝕜)
  · simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
  · exact le_of_eq CStarRing.norm_one

private theorem removeNth_last {α : Type*} (T : ℕ) (ω : Fin (T + 1) → α) :
    (Fin.last T).removeNth ω = Fin.init ω := by ext j; simp [Fin.removeNth, Fin.init]

private noncomputable def sandwichCLM [Fintype n] (A B : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ A * Y * B
      map_add' := fun Y Z ↦ by noncomm_ring
      map_smul' := fun c Y ↦ by simp }

@[simp]
private theorem sandwichCLM_apply [Fintype n] (A B Y : Matrix n n ℝ) :
    sandwichCLM A B Y = A * Y * B := rfl

private theorem integral_sandwichCLM [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Matrix n n ℝ) {f : Ω → Matrix n n ℝ} (hf : Integrable f μ) :
    ∫ ω, A * f ω * B ∂μ = A * (∫ ω, f ω ∂μ) * B := by
  have h := (sandwichCLM A B).integral_comp_comm hf; simp_rw [sandwichCLM_apply] at h; exact h

private noncomputable def vecQuadFormCLM [Fintype n] (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ v ⬝ᵥ (X *ᵥ v)
      map_add' := fun X Y ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by simp [smul_mulVec, dotProduct_smul] }

private theorem dotProduct_mulVec_conj [Fintype n] (W X : Matrix n n ℝ) (v : n → ℝ) :
    (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v)) = v ⬝ᵥ ((Wᵀ * X * W) *ᵥ v) := by
  rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, vecMul_vecMul,
    ← Matrix.mul_assoc, ← dotProduct_mulVec]

private theorem integrable_mul_const_mul_transpose {α : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace α] {ν : Measure α} {F G : α → Matrix n n ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : Integrable (fun x ↦ ‖F x‖ ^ 2) ν) (hG2 : Integrable (fun x ↦ ‖G x‖ ^ 2) ν)
    (X : Matrix n n ℝ) : Integrable (fun x ↦ F x * X * (G x)ᵀ) ν := by
  refine ((hF2.add hG2).const_mul ‖X‖).mono'
    (measurable_matrix_mul (measurable_matrix_mul hFm measurable_const)
      (measurable_matrix_transpose hGm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  have h1 : ‖F x * X * (G x)ᵀ‖ ≤ ‖F x‖ * ‖X‖ * ‖G x‖ := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
      (by rw [norm_transpose_eq]))
  have hsq : ‖F x‖ * ‖G x‖ ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), mul_nonneg (norm_nonneg (F x)) (norm_nonneg (G x))]
  nlinarith [norm_nonneg X]

/-- Under `L^2` integrability `Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ`, the integrand
`ω ↦ B ω * X * B ω` of `markovOp μ B X` is Bochner integrable for every `X`. -/
theorem integrable_markovOp_integrand_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ B ω * X * B ω) μ := by
  have h2 : Integrable (fun ω ↦ ‖(B ω)ᵀ‖ ^ 2) μ := by simp_rw [norm_transpose_eq]; exact hB_int2
  simpa only [transpose_transpose] using integrable_mul_const_mul_transpose hB_meas
    (measurable_matrix_transpose hB_meas) hB_int2 h2 X

/-- Additivity of `markovOp` under `L^2` integrability. -/
theorem markovOp_add_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (X Y : Matrix n n ℝ) :
    markovOp μ B (X + Y) = markovOp μ B X + markovOp μ B Y := by
  rw [markovOp_def, show (fun ω ↦ B ω * (X + Y) * B ω) = fun ω ↦ B ω * X * B ω + B ω * Y * B ω
      from funext fun ω ↦ by noncomm_ring,
    integral_add (integrable_markovOp_integrand_of_int2 hB_meas hB_int2 X)
      (integrable_markovOp_integrand_of_int2 hB_meas hB_int2 Y)]; rfl

/-- Subtractivity of `markovOp` under `L^2` integrability. -/
theorem markovOp_sub_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (X Y : Matrix n n ℝ) :
    markovOp μ B (X - Y) = markovOp μ B X - markovOp μ B Y := by
  rw [markovOp_def, show (fun ω ↦ B ω * (X - Y) * B ω) = fun ω ↦ B ω * X * B ω - B ω * Y * B ω
      from funext fun ω ↦ by noncomm_ring,
    integral_sub (integrable_markovOp_integrand_of_int2 hB_meas hB_int2 X)
      (integrable_markovOp_integrand_of_int2 hB_meas hB_int2 Y)]; rfl

/-- Loewner monotonicity of `markovOp` for random symmetric matrices under `L^2` integrability. -/
theorem markovOp_mono_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_symm : ∀ ω, (B ω).IsSymm) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    {M N : Matrix n n ℝ} (hMN : M ≤ N) : markovOp μ B M ≤ markovOp μ B N := by
  rw [← sub_nonneg, ← markovOp_sub_of_int2 hB_meas hB_int2 N M]
  exact markovOp_nonneg μ hB_symm (sub_nonneg.mpr hMN)

/-- Additivity of `(markovOp μ B)^[T]` under `L^2` integrability. -/
theorem iterate_markovOp_add_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X Y : Matrix n n ℝ) :
    (markovOp μ B)^[T] (X + Y) = (markovOp μ B)^[T] X + (markovOp μ B)^[T] Y := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterate_markovOp_succ, ih, markovOp_add_of_int2 hB_meas hB_int2,
      iterate_markovOp_succ, iterate_markovOp_succ]

/-- Subtractivity of `(markovOp μ B)^[T]` under `L^2` integrability. -/
theorem iterate_markovOp_sub_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X Y : Matrix n n ℝ) :
    (markovOp μ B)^[T] (X - Y) = (markovOp μ B)^[T] X - (markovOp μ B)^[T] Y := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterate_markovOp_succ, ih, markovOp_sub_of_int2 hB_meas hB_int2,
      iterate_markovOp_succ, iterate_markovOp_succ]

/-- Loewner monotonicity of `(markovOp μ B)^[T]` under `L^2` integrability. -/
theorem iterate_markovOp_mono_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_symm : ∀ ω, (B ω).IsSymm) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (T : ℕ) {M N : Matrix n n ℝ} (hMN : M ≤ N) :
    (markovOp μ B)^[T] M ≤ (markovOp μ B)^[T] N := by
  induction T with
  | zero => exact hMN
  | succ T ih => rw [iterate_markovOp_succ,
    iterate_markovOp_succ]; exact markovOp_mono_of_int2 hB_meas hB_symm hB_int2 ih

private theorem identDistrib_removeNth [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℕ) (t : Fin (T + 1)) :
    ProbabilityTheory.IdentDistrib t.removeNth id (iidMeasure μ (T + 1)) (iidMeasure μ T) :=
  let hmp := measurePreserving_removeNth μ T t
  { aemeasurable_fst := hmp.measurable.aemeasurable
    aemeasurable_snd := measurable_id.aemeasurable
    map_eq := by rw [hmp.map_eq, Measure.map_id] }

private theorem measurePreserving_piFinSuccAbove_last [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) (Fin.last m))
      (iidMeasure μ (m + 1)) (μ.prod (iidMeasure μ m)) := by
  simpa only [iidMeasure_def] using
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)

private theorem integrable_norm_sq_iidProdMatrix [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) :
    Integrable (fun ω ↦ ‖iidProdMatrix B T ω‖ ^ 2) (iidMeasure μ T) := by
  induction T with
  | zero => simp only [iidProdMatrix_zero]; exact integrable_const _
  | succ T ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ω) (Fin.last T)
    have hmp := measurePreserving_piFinSuccAbove_last μ T
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hB_int2.mul_prod ih)
    refine hcomp.mono'
      ((measurable_iidProdMatrix hB_meas (T + 1)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), iidProdMatrix_succ, Function.comp_apply,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by ring)

private theorem integrable_iidProdMatrix_conj_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (T : ℕ) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ) (iidMeasure μ T) :=
  integrable_mul_const_mul_transpose (measurable_iidProdMatrix hB_meas T)
    (measurable_iidProdMatrix hB_meas T) (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 T)
    (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 T) X

private theorem integrable_transpose_iidProdMatrix_conj_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (T : ℕ) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω) (iidMeasure μ T) := by
  have hm := measurable_matrix_transpose (measurable_iidProdMatrix hB_meas T)
  have h2 : Integrable (fun ω ↦ ‖(iidProdMatrix B T ω)ᵀ‖ ^ 2) (iidMeasure μ T) := by
    simp_rw [norm_transpose_eq]; exact integrable_norm_sq_iidProdMatrix hB_meas hB_int2 T
  simpa only [transpose_transpose] using integrable_mul_const_mul_transpose hm hm h2 h2 X

private theorem integrable_iidLeaveOneOutMatrix_conj_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (T : ℕ) (t : Fin (T + 1)) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ iidLeaveOneOutMatrix B T ω t.val * X * (iidLeaveOneOutMatrix B T ω t.val)ᵀ)
      (iidMeasure μ (T + 1)) := by
  simp_rw [iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth B T _ t]
  have hm := measurable_iidProdMatrix hB_meas T
  have hf_meas := measurable_matrix_mul
    (measurable_matrix_mul hm (measurable_const : Measurable (fun _ : Fin T → Ω ↦ X)))
    (measurable_matrix_transpose hm)
  exact ((identDistrib_removeNth μ T t).comp hf_meas).integrable_iff.mpr
    (integrable_iidProdMatrix_conj_of_int2 hB_meas hB_int2 T X)

private theorem integrable_norm_sq_prod_mul_iidProdMatrix [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) :
    Integrable (fun p : Ω × (Fin T → Ω) ↦ ‖B p.1 * iidProdMatrix B T p.2‖ ^ 2)
      (μ.prod (iidMeasure μ T)) := by
  have hm1 : Measurable (fun p : Ω × (Fin T → Ω) ↦ B p.1 * iidProdMatrix B T p.2) :=
    measurable_matrix_mul (hB_meas.comp measurable_fst)
      ((measurable_iidProdMatrix hB_meas T).comp measurable_snd)
  refine (hB_int2.mul_prod (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 T)).mono'
    (hm1.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by ring)

/-- Product representation of `(markovOp μ B)^[T] X` under `L^2` integrability. -/
theorem iterate_markovOp_eq_integral_iidProdMatrix_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X =
      ∫ ω, iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ ∂(iidMeasure μ T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [iterate_markovOp_succ, markovOp_eq_integral_mul_transpose μ hB_symm, ih]
    have hintT := integrable_iidProdMatrix_conj_of_int2 (μ := μ) hB_meas hB_int2 T X
    have hstep1 : (∫ a, B a * (∫ ω', iidProdMatrix B T ω' * X * (iidProdMatrix B T ω')ᵀ
          ∂(iidMeasure μ T)) * (B a)ᵀ ∂μ) =
        ∫ a, (∫ ω', (B a * iidProdMatrix B T ω') * X * (B a * iidProdMatrix B T ω')ᵀ
          ∂(iidMeasure μ T)) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_); dsimp only
      rw [← integral_sandwichCLM (iidMeasure μ T) (B a) (B a)ᵀ hintT]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ by
        simp [Matrix.transpose_mul, Matrix.mul_assoc])
    have hm1 : Measurable (fun p : Ω × (Fin T → Ω) ↦ B p.1 * iidProdMatrix B T p.2) :=
      measurable_matrix_mul (hB_meas.comp measurable_fst)
        ((measurable_iidProdMatrix hB_meas T).comp measurable_snd)
    have h2 := integrable_norm_sq_prod_mul_iidProdMatrix hB_meas hB_int2 T
    have hg_int := integrable_mul_const_mul_transpose hm1 hm1 h2 h2 X
    rw [hstep1, ← MeasureTheory.integral_prod _ hg_int,
      ← (measurePreserving_piFinSuccAbove_last μ T).integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω)) * X *
        (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω))ᵀ =
      iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ
    rw [← iidProdMatrix_succ]

/-- Dual transpose product representation of `(markovOp μ B)^[T] X` under `L^2` integrability. -/
theorem iterate_markovOp_eq_integral_transpose_iidProdMatrix_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X =
      ∫ ω, (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω ∂(iidMeasure μ T) := by
  induction T generalizing X with
  | zero => simp
  | succ T ih =>
    rw [iterate_markovOp_succ', ih (markovOp μ B X)]
    have hint1 := integrable_markovOp_integrand_of_int2 hB_meas hB_int2 X
    have hstep1 : (∫ ω', (iidProdMatrix B T ω')ᵀ * (markovOp μ B X) * iidProdMatrix B T ω'
          ∂(iidMeasure μ T)) =
        ∫ ω', (∫ a, (B a * iidProdMatrix B T ω')ᵀ * X * (B a * iidProdMatrix B T ω') ∂μ)
          ∂(iidMeasure μ T) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_); dsimp only
      rw [markovOp_def,
        ← integral_sandwichCLM μ (iidProdMatrix B T ω')ᵀ (iidProdMatrix B T ω') hint1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
        simp [Matrix.transpose_mul, (hB_symm a).eq, Matrix.mul_assoc])
    have hm1 : Measurable (fun p : Ω × (Fin T → Ω) ↦ (B p.1 * iidProdMatrix B T p.2)ᵀ) :=
      measurable_matrix_transpose (measurable_matrix_mul (hB_meas.comp measurable_fst)
        ((measurable_iidProdMatrix hB_meas T).comp measurable_snd))
    have h2 : Integrable (fun p : Ω × (Fin T → Ω) ↦ ‖(B p.1 * iidProdMatrix B T p.2)ᵀ‖ ^ 2)
        (μ.prod (iidMeasure μ T)) := by
      simp_rw [norm_transpose_eq]; exact integrable_norm_sq_prod_mul_iidProdMatrix hB_meas hB_int2 T
    have hg_int : Integrable (fun p : Ω × (Fin T → Ω) ↦
        (B p.1 * iidProdMatrix B T p.2)ᵀ * X * (B p.1 * iidProdMatrix B T p.2))
        (μ.prod (iidMeasure μ T)) := by
      simpa only [transpose_transpose] using integrable_mul_const_mul_transpose hm1 hm1 h2 h2 X
    rw [hstep1, ← MeasureTheory.integral_prod_symm _ hg_int,
      ← (measurePreserving_piFinSuccAbove_last μ T).integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω))ᵀ * X *
        (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω)) =
      (iidProdMatrix B (T + 1) ω)ᵀ * X * iidProdMatrix B (T + 1) ω
    rw [← iidProdMatrix_succ]

/-- Quadratic-form expectation along `iidProdMatrix` under `L^2` integrability. -/
theorem integral_dotProduct_iidProdMatrix_mulVec_of_int2 [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X : Matrix n n ℝ) (v : n → ℝ) :
    ∫ ω, (iidProdMatrix B T ω *ᵥ v) ⬝ᵥ (X *ᵥ (iidProdMatrix B T ω *ᵥ v))
      ∂(iidMeasure μ T) = v ⬝ᵥ (((markovOp μ B)^[T] X) *ᵥ v) := by
  have hint := integrable_transpose_iidProdMatrix_conj_of_int2 hB_meas hB_int2 T X
  rw [iterate_markovOp_eq_integral_transpose_iidProdMatrix_of_int2 hB_meas hB_symm hB_int2 T X]
  change (∫ ω, (iidProdMatrix B T ω *ᵥ v) ⬝ᵥ (X *ᵥ (iidProdMatrix B T ω *ᵥ v))
      ∂(iidMeasure μ T)) =
    vecQuadFormCLM v (∫ ω, (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω ∂(iidMeasure μ T))
  rw [← (vecQuadFormCLM v).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    dotProduct_mulVec_conj (iidProdMatrix B T ω) X v)

/-- Leave-one-out expectation identity for `(markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X`
under `L^2` integrability. -/
theorem leaveOneOut_identity_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X =
      (1 / (T + 1 : ℝ)) • ∫ ω, ∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
        ∂(iidMeasure μ (T + 1)) := by
  have hint_term : ∀ k ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
        iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
        (iidMeasure μ (T + 1)) := fun k hk ↦
    (integrable_iidLeaveOneOutMatrix_conj_of_int2 hB_meas hB_int2 T
      ⟨k, Finset.mem_range.mp hk⟩ X).sub
      (integrable_iidProdMatrix_conj_of_int2 hB_meas hB_int2 (T + 1) X)
  rw [integral_finsetSum (Finset.range (T + 1)) hint_term]
  have hsum :
      (∑ k ∈ Finset.range (T + 1),
        ∫ ω, (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
          ∂(iidMeasure μ (T + 1))) =
      ∑ _k ∈ Finset.range (T + 1), ((markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    let t : Fin (T + 1) := ⟨k, Finset.mem_range.mp hk⟩
    rw [integral_sub (integrable_iidLeaveOneOutMatrix_conj_of_int2 hB_meas hB_int2 T t X)
      (integrable_iidProdMatrix_conj_of_int2 hB_meas hB_int2 (T + 1) X)]
    have hm := measurable_iidProdMatrix hB_meas T
    have hf_meas := measurable_matrix_mul
      (measurable_matrix_mul hm (measurable_const : Measurable (fun _ : Fin T → Ω ↦ X)))
      (measurable_matrix_transpose hm)
    have h1 : (∫ ω, iidLeaveOneOutMatrix B T ω t.val * X *
          (iidLeaveOneOutMatrix B T ω t.val)ᵀ ∂(iidMeasure μ (T + 1))) =
          (markovOp μ B)^[T] X := by
      simp_rw [iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth B T _ t]
      have heq := ((identDistrib_removeNth μ T t).comp hf_meas).integral_eq; dsimp at heq
      rw [heq, iterate_markovOp_eq_integral_iidProdMatrix_of_int2 hB_meas hB_symm hB_int2 T X]
    dsimp [t] at h1
    rw [h1,
      iterate_markovOp_eq_integral_iidProdMatrix_of_int2 (μ := μ) hB_meas hB_symm hB_int2 (T + 1) X]
  rw [hsum, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    show (1 / (T + 1 : ℝ)) * ((T + 1 : ℕ) : ℝ) = 1 from by
      push_cast; exact one_div_mul_cancel (by positivity), one_smul]

/-! ### 4. Unit-Circle Contraction & Mean-Contraction Expectation Bounds -/

private theorem integrable_of_int2 [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) :
    Integrable B μ := by
  refine ((integrable_const (1 : ℝ)).add hB_int2).mono' hB_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  by_cases h1 : ‖B ω‖ ≤ 1
  · linarith [sq_nonneg ‖B ω‖]
  · have hlt : 1 < ‖B ω‖ := lt_of_not_ge h1; nlinarith

/-- Pointwise unit-circle identity for a symmetric factor `B`:
if `B` is symmetric and `‖z‖ = 1`, then
`E(z) * E(z)ᴴ = complexifyMatrix (1 - (2 - 2 * z.re) • (B - B * B))` and `0 ≤ 2 - 2 * z.re`. -/
theorem complexInterpFactor_mul_conjTranspose_unit [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) {z : ℂ} (hz : ‖z‖ = 1) :
    (complexifyMatrix B + z • (1 - complexifyMatrix B)) *
      (complexifyMatrix B + z • (1 - complexifyMatrix B))ᴴ =
      complexifyMatrix (1 - (2 - 2 * z.re) • (B - B * B)) ∧
      0 ≤ 2 - 2 * z.re := by
  refine ⟨?_, by linarith [hz ▸ Complex.re_le_norm z]⟩
  let BC : Matrix n n ℂ := complexifyMatrix B
  change (BC + z • (1 - BC)) * (BC + z • (1 - BC))ᴴ =
    complexifyMatrix (1 - (2 - 2 * z.re) • (B - B * B))
  have hBC : BCᴴ = BC := by rw [complexifyMatrix_conjTranspose, hB.eq]
  have hconj : (BC + z • (1 - BC))ᴴ = BC + star z • (1 - BC) := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hBC]
  have h1 : BC * (1 - BC) = BC - BC * BC := by noncomm_ring
  have h2 : (1 - BC) * BC = BC - BC * BC := by noncomm_ring
  have h3 : (1 - BC) * (1 - BC) = 1 - BC - BC + BC * BC := by noncomm_ring
  have hzz : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hzadd : star z + z = ((2 * z.re : ℝ) : ℂ) := by
    rw [add_comm, RCLike.star_def, Complex.add_conj]
  have hexpand : (BC + z • (1 - BC)) * (BC + z • (1 - BC))ᴴ =
      BC * BC + ((2 * z.re : ℝ) : ℂ) • (BC - BC * BC) + (1 - BC - BC + BC * BC) := by
    rw [hconj, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, h1, h2, h3, hzz, one_smul]
    calc
      BC * BC + z • (BC - BC * BC) + (star z • (BC - BC * BC) + (1 - BC - BC + BC * BC))
        = BC * BC + (star z + z) • (BC - BC * BC) + (1 - BC - BC + BC * BC) := by
          rw [add_smul]; abel
      _ = BC * BC + ((2 * z.re : ℝ) : ℂ) • (BC - BC * BC) + (1 - BC - BC + BC * BC) := by
          rw [hzadd]
  rw [hexpand]; ext i j
  simp only [BC, ← complexifyMatrix_mul, ← complexifyMatrix_one, complexifyMatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

private noncomputable def conjMulCLM [Fintype n] (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ A * Y * Aᴴ
      map_add' := fun Y Z ↦ by noncomm_ring
      map_smul' := fun (r : ℝ) Y ↦ by ext i j; simp [Algebra.smul_def] }

private theorem integral_mono_complex [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω → Matrix n n ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ ω, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [← sub_nonneg, ← integral_sub hg hf]
  exact integral_nonneg_of_forall_complex μ fun ω ↦ sub_nonneg.mpr (h ω)

private theorem integrable_complexInterpFactor_mul_conjTranspose [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun ω ↦ (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω))) *
      (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω)))ᴴ) μ := by
  have hintB := integrable_of_int2 hB_meas hB_int2
  have hintBB : Integrable (fun ω ↦ B ω * B ω) μ := by
    simpa using integrable_markovOp_integrand_of_int2 hB_meas hB_int2 (1 : Matrix n n ℝ)
  have hint_real := (integrable_const (1 : Matrix n n ℝ)).sub
    ((hintB.sub hintBB).smul (2 - 2 * z.re))
  have heq : (fun ω ↦ (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω))) *
        (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω)))ᴴ) =
      fun ω ↦ complexifyMatrix ((1 : Matrix n n ℝ) - (2 - 2 * z.re) • (B ω - B ω * B ω)) := by
    ext ω i j; rw [(complexInterpFactor_mul_conjTranspose_unit (hB_symm ω) hz).1]
  exact heq ▸ integrable_complexifyMatrix hint_real

/-- Single-step expectation contraction on the unit circle under `hB_mean`:
`∫ ω, E(z, ω) * E(z, ω)ᴴ ∂μ ≤ 1` whenever `‖z‖ = 1`. -/
theorem integral_complexInterpFactor_mul_conjTranspose_le_one [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∫ ω, (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω))) *
      (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω)))ᴴ ∂μ ≤ 1 := by
  have hintB := integrable_of_int2 hB_meas hB_int2
  have hintBB : Integrable (fun ω ↦ B ω * B ω) μ := by
    simpa using integrable_markovOp_integrand_of_int2 hB_meas hB_int2 (1 : Matrix n n ℝ)
  have heq : (fun ω ↦ (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω))) *
        (complexifyMatrix (B ω) + z • (1 - complexifyMatrix (B ω)))ᴴ) =
      fun ω ↦ complexifyMatrix ((1 : Matrix n n ℝ) - (2 - 2 * z.re) • (B ω - B ω * B ω)) := by
    ext ω i j; rw [(complexInterpFactor_mul_conjTranspose_unit (hB_symm ω) hz).1]
  have hsub := integral_sub (integrable_const (1 : Matrix n n ℝ))
    ((hintB.sub hintBB).smul (2 - 2 * z.re))
  dsimp at hsub
  rw [heq, ← integral_complexifyMatrix μ, ← complexifyMatrix_one, complexifyMatrix_le_iff,
    hsub, integral_const, probReal_univ, one_smul, integral_smul, integral_sub hintB hintBB,
    sub_le_self_iff]
  exact smul_nonneg (by linarith [hz ▸ Complex.re_le_norm z]) (sub_nonneg.mpr hB_mean)

private theorem measurable_complexInterpFactor {α : Type*} [MeasurableSpace α]
    [DecidableEq n] {f : α → Matrix n n ℝ} (hf : Measurable f) (z : ℂ) :
    Measurable (fun x ↦ complexifyMatrix (f x) + z • (1 - complexifyMatrix (f x))) := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, complexifyMatrix_apply,
    smul_eq_mul]
  exact (Complex.continuous_ofReal.measurable.comp hf.eval_matrix).add
    (measurable_const.mul (measurable_const.sub
      (Complex.continuous_ofReal.measurable.comp hf.eval_matrix)))

private theorem measurable_complexInterpProd_iidSample [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (m : ℕ) (z : ℂ) :
    Measurable (fun ω : Fin m → Ω ↦ complexInterpProd (iidSample B m ω) m z) := by
  have hfac : ∀ k, Measurable (fun ω : Fin m → Ω ↦ complexInterpFactor (iidSample B m ω) k z) :=
    fun k ↦ measurable_complexInterpFactor (measurable_iidSample hB_meas m k) z
  have haux : ∀ r, Measurable (fun ω : Fin m → Ω ↦
      prefixProd (fun k ↦ complexInterpFactor (iidSample B m ω) k z) r) := by
    intro r; induction r with
    | zero => exact measurable_const
    | succ r ih =>
      simp only [prefixProd_succ]; rw [Matrix.measurable_iff]; intro i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦ (hfac r).eval_matrix.mul ih.eval_matrix
  exact haux m

private theorem complexInterpProd_iidSample_succ [Fintype n] [DecidableEq n]
    (B : Ω → Matrix n n ℝ) (m : ℕ) (z : ℂ) (ω : Fin (m + 1) → Ω) :
    complexInterpProd (iidSample B (m + 1) ω) (m + 1) z =
      (complexifyMatrix (B (ω (Fin.last m))) + z • (1 - complexifyMatrix (B (ω (Fin.last m))))) *
        complexInterpProd (iidSample B m ((Fin.last m).removeNth ω)) m z := by
  rw [complexInterpProd_succ]; congr 1
  · simp only [complexInterpFactor_def, iidSample_of_lt B ω (Nat.lt_succ_self m)]; rfl
  · refine prefixProd_congr fun k hk ↦ ?_
    simp only [complexInterpFactor_def]
    have hsam : iidSample B (m + 1) ω k = iidSample B m ((Fin.last m).removeNth ω) k := by
      rw [iidSample_of_lt B ω (Nat.lt_succ_of_lt hk),
        iidSample_of_lt B ((Fin.last m).removeNth ω) hk, removeNth_last]; rfl
    rw [hsam]

private theorem integrable_norm_sq_complexInterp [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun a ↦ ‖complexifyMatrix (B a) + z • (1 - complexifyMatrix (B a))‖ ^ 2) μ := by
  have hm := measurable_complexInterpFactor hB_meas z
  have h1_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_matrix_one_le
  refine ((hB_int2.const_mul 8).add (integrable_const 2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
  have hsub : ‖(1 : Matrix n n ℂ) - complexifyMatrix (B a)‖ ≤ 1 + ‖B a‖ := by
    linarith [norm_sub_le (1 : Matrix n n ℂ) (complexifyMatrix (B a)),
      norm_complexifyMatrix (B a)]
  have hEa : ‖complexifyMatrix (B a) + z • (1 - complexifyMatrix (B a))‖ ≤ 2 * ‖B a‖ + 1 := by
    have hmul : ‖z • ((1 : Matrix n n ℂ) - complexifyMatrix (B a))‖ ≤ 1 + ‖B a‖ := by
      rw [norm_smul, hz, one_mul]; exact hsub
    linarith [norm_add_le (complexifyMatrix (B a)) (z • (1 - complexifyMatrix (B a))),
      norm_complexifyMatrix (B a)]
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hEa 2
  nlinarith [sq_nonneg (2 * ‖B a‖ - 1)]

private theorem norm_sq_and_integrable_complexInterpProd [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun ω ↦ ‖complexInterpProd (iidSample B m ω) m z‖ ^ 2) (iidMeasure μ m) ∧
      Integrable (fun ω ↦ complexInterpProd (iidSample B m ω) m z *
        (complexInterpProd (iidSample B m ω) m z)ᴴ) (iidMeasure μ m) ∧
      ∫ ω, complexInterpProd (iidSample B m ω) m z *
        (complexInterpProd (iidSample B m ω) m z)ᴴ ∂(iidMeasure μ m) ≤ 1 := by
  let E : Ω → Matrix n n ℂ := fun a ↦ complexifyMatrix (B a) + z • (1 - complexifyMatrix (B a))
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [complexInterpProd_zero_left]; exact integrable_const _
    · simp only [complexInterpProd_zero_left, conjTranspose_one, mul_one]; exact integrable_const _
    · simp only [complexInterpProd_zero_left, conjTranspose_one, mul_one,
        integral_const, probReal_univ, one_smul, le_refl]
  | succ m ih =>
    rcases ih with ⟨ih_sq, ih_mat, ih_le⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) (Fin.last m)
    have hmp := measurePreserving_piFinSuccAbove_last μ m
    have hE_meas : Measurable E := measurable_complexInterpFactor hB_meas z
    have hprod_sq := (integrable_norm_sq_complexInterp hB_meas hB_int2 hz).mul_prod ih_sq
    have hF_meas := measurable_complexInterpProd_iidSample hB_meas m z
    have hF1_meas := measurable_complexInterpProd_iidSample hB_meas (m + 1) z
    have h1 : Integrable (fun ω ↦ ‖complexInterpProd (iidSample B (m + 1) ω) (m + 1) z‖ ^ 2)
        (iidMeasure μ (m + 1)) := by
      refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_sq).mono'
        (hF1_meas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), complexInterpProd_iidSample_succ,
        Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by ring)
    let g : Ω × (Fin m → Ω) → Matrix n n ℂ := fun p ↦
      (E p.1 * complexInterpProd (iidSample B m p.2) m z) *
        (E p.1 * complexInterpProd (iidSample B m p.2) m z)ᴴ
    have hg_meas : Measurable g := by
      have hm1 : Measurable (fun p : Ω × (Fin m → Ω) ↦
          E p.1 * complexInterpProd (iidSample B m p.2) m z) := by
        rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun _ _ ↦
          (hE_meas.comp measurable_fst).eval_matrix.mul (hF_meas.comp measurable_snd).eval_matrix
      rw [Matrix.measurable_iff]; intro i j; simp only [g, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦
        hm1.eval_matrix.mul (continuous_star.measurable.comp hm1.eval_matrix)
    have hg_int : Integrable g (μ.prod (iidMeasure μ m)) := by
      refine hprod_sq.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      have hnorm : ‖g p‖ ≤ ‖E p.1 * complexInterpProd (iidSample B m p.2) m z‖ ^ 2 :=
        (norm_mul_le _ _).trans_eq (by rw [← star_eq_conjTranspose, norm_star]; ring)
      exact hnorm.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by ring))
    have hcomp_eq : (fun ω ↦ g (e ω)) = fun ω ↦
        complexInterpProd (iidSample B (m + 1) ω) (m + 1) z *
          (complexInterpProd (iidSample B (m + 1) ω) (m + 1) z)ᴴ := by
      ext ω; rw [complexInterpProd_iidSample_succ]; rfl
    have h2 : Integrable (fun ω ↦ complexInterpProd (iidSample B (m + 1) ω) (m + 1) z *
        (complexInterpProd (iidSample B (m + 1) ω) (m + 1) z)ᴴ) (iidMeasure μ (m + 1)) :=
      hcomp_eq ▸ (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int
    refine ⟨h1, h2, ?_⟩
    rw [← hcomp_eq, hmp.integral_comp' g, MeasureTheory.integral_prod g hg_int]
    let M : Matrix n n ℂ := ∫ ω', complexInterpProd (iidSample B m ω') m z *
      (complexInterpProd (iidSample B m ω') m z)ᴴ ∂(iidMeasure μ m)
    have hinner : (fun a ↦ ∫ ω', g (a, ω') ∂(iidMeasure μ m)) = fun a ↦ E a * M * (E a)ᴴ := by
      ext a
      have hcomm := (conjMulCLM (E a)).integral_comp_comm ih_mat
      rw [show (fun ω' ↦ g (a, ω')) = fun ω' ↦ conjMulCLM (E a)
          (complexInterpProd (iidSample B m ω') m z *
            (complexInterpProd (iidSample B m ω') m z)ᴴ) from
          funext fun ω' ↦ by simp [g, conjMulCLM, conjTranspose_mul, Matrix.mul_assoc], hcomm]; rfl
    rw [hinner]
    have hmono : ∫ a, E a * M * (E a)ᴴ ∂μ ≤ ∫ a, E a * (E a)ᴴ ∂μ := by
      refine integral_mono_complex μ (hinner ▸ hg_int.integral_prod_left)
        (integrable_complexInterpFactor_mul_conjTranspose hB_meas hB_symm hB_int2 hz) fun a ↦ ?_
      simpa [star_eq_conjTranspose] using star_right_conjugate_le_conjugate ih_le (E a)
    exact hmono.trans
      (integral_complexInterpFactor_mul_conjTranspose_le_one hB_meas hB_symm hB_int2 hB_mean hz)

/-- Multi-step expectation contraction on the unit circle under `hB_mean`:
`∫ ω, complexInterpProd (iidSample B m ω) m z * (complexInterpProd (iidSample B m ω) m z)ᴴ
  ∂(iidMeasure μ m) ≤ 1` whenever `‖z‖ = 1`. -/
theorem integral_complexInterpProd_mul_conjTranspose_le_one [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∫ ω, complexInterpProd (iidSample B m ω) m z *
      (complexInterpProd (iidSample B m ω) m z)ᴴ ∂(iidMeasure μ m) ≤ 1 :=
  (norm_sq_and_integrable_complexInterpProd hB_meas hB_symm hB_int2 hB_mean m hz).2.2

private theorem measurable_firstOrderDiff_iidSample [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (m k : ℕ) :
    Measurable (fun ω : Fin m → Ω ↦ firstOrderDiff (iidSample B m ω) m k) := by
  simp_rw [firstOrderDiff_def, leaveOneOutProd_def]
  have hpref : ∀ r, Measurable (fun ω : Fin m → Ω ↦ prefixProd (iidSample B m ω) r) := by
    intro r; induction r with
    | zero => exact measurable_const
    | succ r ih =>
      simp only [prefixProd_succ]; exact measurable_matrix_mul (measurable_iidSample hB_meas m r) ih
  have hsuff : ∀ r, Measurable (fun ω : Fin m → Ω ↦ suffixProd (iidSample B m ω) r (k + 1)) := by
    intro r; induction r with
    | zero => exact measurable_const
    | succ r ih =>
      by_cases hkr : k + 1 ≤ r
      · simp only [suffixProd_succ_of_le _ hkr]
        exact measurable_matrix_mul (measurable_iidSample hB_meas m r) ih
      · simp only [suffixProd_of_le _ (Nat.gt_of_not_le hkr)]; exact measurable_const
  exact (measurable_matrix_mul (hsuff m) (hpref k)).sub (hpref m)

private theorem prefixProd_iidSample_eq_of_le [Fintype n] [DecidableEq n]
    (B : Ω → Matrix n n ℝ) {m k : ℕ} (hk : m ≤ k) (ω : Fin m → Ω) :
    prefixProd (iidSample B m ω) k = prefixProd (iidSample B m ω) m := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [prefixProd_succ, iidSample_of_le B ω hmk, one_mul, ih hmk]

private theorem integrable_norm_sq_firstOrderDiff_iidSample [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (m k : ℕ) :
    Integrable (fun ω : Fin m → Ω ↦ ‖firstOrderDiff (iidSample B m ω) m k‖ ^ 2)
      (iidMeasure μ m) := by
  have hm := measurable_firstOrderDiff_iidSample hB_meas m k
  by_cases hkm : k < m
  · obtain ⟨T, rfl⟩ : ∃ T, m = T + 1 := ⟨m - 1, by omega⟩
    let t : Fin (T + 1) := ⟨k, hkm⟩
    have hloo : (fun ω : Fin (T + 1) → Ω ↦
        ‖leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k‖ ^ 2) =
        fun ω ↦ ‖iidProdMatrix B T (t.removeNth ω)‖ ^ 2 := by
      ext ω; rw [← iidLeaveOneOutMatrix_def,
        ← iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth B T ω t]
    have hint_loo : Integrable (fun ω : Fin (T + 1) → Ω ↦
        ‖leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k‖ ^ 2) (iidMeasure μ (T + 1)) :=
      hloo ▸ ((identDistrib_removeNth μ T t).comp
        ((measurable_iidProdMatrix hB_meas T).norm.pow_const 2)).integrable_iff.mpr
        (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 T)
    refine ((hint_loo.add (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 (T + 1))).const_mul
      2).mono' (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), firstOrderDiff_def]
    simp only [Pi.add_apply, iidProdMatrix_def] at *
    have hsub := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k)
        (prefixProd (iidSample B (T + 1) ω) (T + 1))) 2
    nlinarith [sq_nonneg (‖leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k‖ -
      ‖prefixProd (iidSample B (T + 1) ω) (T + 1)‖)]
  · have hge : m ≤ k := Nat.le_of_not_lt hkm
    have heq : (fun ω : Fin m → Ω ↦ ‖firstOrderDiff (iidSample B m ω) m k‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext ω; rw [firstOrderDiff_def, leaveOneOutProd_def,
        suffixProd_of_le _ (Nat.le_trans hge (Nat.le_succ k)), one_mul,
        prefixProd_iidSample_eq_of_le B hge ω, sub_self, norm_zero]; norm_num
    exact heq ▸ integrable_zero _ _ _

private theorem sq_sum_range_le_mul_sum_sq (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range m, f k) ^ 2 ≤ (m : ℝ) * ∑ k ∈ Finset.range m, f k ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    have hcs : 0 ≤ ∑ k ∈ Finset.range m, (f k - f m) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hid : (∑ k ∈ Finset.range m, (f k - f m) ^ 2) = (∑ k ∈ Finset.range m, f k ^ 2) -
        2 * f m * (∑ k ∈ Finset.range m, f k) + (m : ℝ) * f m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    linarith

private theorem integrable_norm_sq_sum_firstOrderDiff [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (m : ℕ) :
    Integrable (fun ω : Fin m → Ω ↦
      ‖∑ k ∈ Finset.range m, firstOrderDiff (iidSample B m ω) m k‖ ^ 2) (iidMeasure μ m) := by
  have hm := Finset.measurable_sum (Finset.range m) fun k _ ↦
    measurable_firstOrderDiff_iidSample hB_meas m k
  refine ((integrable_finsetSum (Finset.range m) fun k _ ↦
      integrable_norm_sq_firstOrderDiff_iidSample hB_meas hB_int2 m k).const_mul (m : ℝ)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_range_le_mul_sum_sq m fun k ↦ ‖firstOrderDiff (iidSample B m ω) m k‖)

private theorem integrable_prefixProd_mul_sum_firstOrderDiff_add [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (T : ℕ) :
    Integrable (fun ω ↦ iidProdMatrix B (T + 1) ω *
        (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k)ᵀ +
        (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k) *
          (iidProdMatrix B (T + 1) ω)ᵀ) (iidMeasure μ (T + 1)) := by
  have hWm := measurable_iidProdMatrix hB_meas (T + 1)
  have hSm := Finset.measurable_sum (Finset.range (T + 1)) fun k _ ↦
    measurable_firstOrderDiff_iidSample hB_meas (T + 1) k
  have hW2 := integrable_norm_sq_iidProdMatrix hB_meas hB_int2 (T + 1)
  have hS2 := integrable_norm_sq_sum_firstOrderDiff hB_meas hB_int2 (T + 1)
  exact (integrable_mul_const_mul_transpose hWm hSm hW2 hS2 1 |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [mul_one])).add
    (integrable_mul_const_mul_transpose hSm hWm hS2 hW2 1 |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [mul_one]))

/-- First-order cross-term expectation bound under `hB_mean`:
`∫ ω, (W_{T+1} * S_{T+1}ᵀ + S_{T+1} * W_{T+1}ᵀ) ∂(iidMeasure μ (T + 1)) ≤ 1`. -/
theorem integral_prefixProd_mul_sum_firstOrderDiff_add_le_one [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (T : ℕ) :
    ∫ ω, (iidProdMatrix B (T + 1) ω *
        (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k)ᵀ +
        (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k) *
          (iidProdMatrix B (T + 1) ω)ᵀ) ∂(iidMeasure μ (T + 1)) ≤ 1 := by
  let ν := iidMeasure μ (T + 1)
  let W : (Fin (T + 1) → Ω) → Matrix n n ℝ := iidProdMatrix B (T + 1)
  let S : (Fin (T + 1) → Ω) → Matrix n n ℝ := fun ω ↦
    ∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k
  have hWm := measurable_iidProdMatrix hB_meas (T + 1)
  have hSm := Finset.measurable_sum (Finset.range (T + 1)) fun k _ ↦
    measurable_firstOrderDiff_iidSample hB_meas (T + 1) k
  have hW2 := integrable_norm_sq_iidProdMatrix hB_meas hB_int2 (T + 1)
  have hS2 := integrable_norm_sq_sum_firstOrderDiff hB_meas hB_int2 (T + 1)
  have hint_sq : Integrable (fun ω ↦ W ω * (W ω)ᵀ + S ω * (S ω)ᵀ) ν :=
    (integrable_mul_const_mul_transpose hWm hWm hW2 hW2 1 |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [W, mul_one])).add
    (integrable_mul_const_mul_transpose hSm hSm hS2 hS2 1 |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [S, mul_one]))
  have hstep1 : ∫ ω, (W ω * (S ω)ᵀ + S ω * (W ω)ᵀ) ∂ν ≤
      ∫ ω, (W ω * (W ω)ᵀ + S ω * (S ω)ᵀ) ∂ν := by
    rw [← sub_nonneg,
      ← integral_sub hint_sq (integrable_prefixProd_mul_sum_firstOrderDiff_add hB_meas hB_int2 T)]
    refine integral_nonneg_of_forall ν fun ω ↦ ?_
    exact (by rw [transpose_sub]; noncomm_ring :
      W ω * (W ω)ᵀ + S ω * (S ω)ᵀ - (W ω * (S ω)ᵀ + S ω * (W ω)ᵀ) =
        (W ω - S ω) * (W ω - S ω)ᵀ) ▸ (posSemidef_self_mul_conjTranspose _).nonneg
  have hstep2 : ∫ ω, (W ω * (W ω)ᵀ + S ω * (S ω)ᵀ) ∂ν ≤ 1 := by
    rw [← complexifyMatrix_le_iff, complexifyMatrix_one, integral_complexifyMatrix]
    have hint_p : ∀ p ∈ Finset.range (T + 2), Integrable (fun ω ↦
        complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p) *
          (complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p))ᴴ) ν :=
      fun p _ ↦ (norm_sq_and_integrable_complexInterpProd hB_meas hB_symm hB_int2 hB_mean
        (T + 1) (norm_rootOfUnity (T + 2) p)).2.1
    have hint_avg : Integrable (fun ω ↦ ((1 / ((T + 2 : ℕ) : ℝ)) : ℂ) •
        ∑ p ∈ Finset.range (T + 2),
          complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p) *
            (complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p))ᴴ) ν :=
      (integrable_finsetSum (Finset.range (T + 2)) hint_p).smul (((1 / ((T + 2 : ℕ) : ℝ)) : ℂ))
    have hle := integral_mono_complex ν (integrable_complexifyMatrix hint_sq) hint_avg
      fun ω ↦ prefixProd_sq_add_sum_firstOrderDiff_sq_le_avg_rootOfUnity
        (iidSample B (T + 1) ω) T
    rw [integral_smul, integral_finsetSum (Finset.range (T + 2)) hint_p] at hle
    have hsum_le :
        (∑ p ∈ Finset.range (T + 2), ∫ ω,
          complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p) *
            (complexInterpProd (iidSample B (T + 1) ω) (T + 1) (rootOfUnity (T + 2) p))ᴴ ∂ν) ≤
        ∑ _p ∈ Finset.range (T + 2), (1 : Matrix n n ℂ) :=
      Finset.sum_le_sum fun p _ ↦
        integral_complexInterpProd_mul_conjTranspose_le_one hB_meas hB_symm hB_int2 hB_mean
          (T + 1) (norm_rootOfUnity (T + 2) p)
    have hsmul_real : ∀ A : Matrix n n ℂ,
        ((1 / ((T + 2 : ℕ) : ℝ)) : ℂ) • A = (1 / ((T + 2 : ℕ) : ℝ)) • A := fun A ↦ by ext i j; simp
    have h12 : (1 / ((T + 2 : ℕ) : ℝ)) •
        (∑ _p ∈ Finset.range (T + 2), (1 : Matrix n n ℂ)) = (1 : Matrix n n ℂ) := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        one_div_mul_cancel (by positivity), one_smul]
    rw [hsmul_real] at hle
    exact hle.trans (h12 ▸ smul_le_smul_of_nonneg_left hsum_le (by positivity))
  exact hstep1.trans hstep2

private theorem integrable_and_integral_one_sub_mul_self [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ (1 - B ω) * (1 - B ω)) μ ∧
      ∫ ω, (1 - B ω) * (1 - B ω) ∂μ =
        (1 : Matrix n n ℝ) - (2 : ℝ) • ∫ ω, B ω ∂μ + ∫ ω, B ω * B ω ∂μ := by
  have hintB := integrable_of_int2 hB_meas hB_int2
  have hintBB : Integrable (fun ω ↦ B ω * B ω) μ := by
    simpa using integrable_markovOp_integrand_of_int2 hB_meas hB_int2 (1 : Matrix n n ℝ)
  have hid : (fun ω ↦ (1 - B ω) * (1 - B ω)) =
      fun ω ↦ (1 : Matrix n n ℝ) - (2 : ℝ) • B ω + B ω * B ω := by
    funext ω; rw [← one_add_one_eq_two, add_smul, one_smul]; noncomm_ring
  have hint12 : Integrable (fun ω ↦ (1 : Matrix n n ℝ) - (2 : ℝ) • B ω) μ :=
    (integrable_const _).sub (hintB.smul (2 : ℝ))
  have hsub12 := integral_sub (integrable_const (1 : Matrix n n ℝ)) (hintB.smul (2 : ℝ))
  dsimp only [Pi.sub_apply, Pi.smul_apply] at hsub12
  refine ⟨hid ▸ hint12.add hintBB, ?_⟩
  rw [hid, integral_add hint12 hintBB, hsub12, integral_const (1 : Matrix n n ℝ), probReal_univ,
    one_smul, integral_smul (2 : ℝ) B]

/-- Under `hB_mean`, the one-step operator satisfies `markovOp μ B 1 ≤ 1`. -/
theorem markovOp_one_le_one_of_mean [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) : markovOp μ B 1 ≤ 1 := by
  have h1B_pos : 0 ≤ ∫ ω, (1 - B ω) * (1 - B ω) ∂μ := by
    refine integral_nonneg_of_forall μ fun ω ↦ ?_
    have hsq : (1 - B ω) * (1 - B ω) = (1 - B ω) * (1 - B ω)ᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, (hB_symm ω).eq]
    exact hsq ▸ (posSemidef_self_mul_conjTranspose (1 - B ω)).nonneg
  rw [(integrable_and_integral_one_sub_mul_self hB_meas hB_int2).2] at h1B_pos
  have hB1 : ∫ ω, B ω ∂μ ≤ 1 := by
    rw [← sub_nonneg]
    have hsub : ((1 : Matrix n n ℝ) - ∫ ω, B ω ∂μ) -
        ((1 : Matrix n n ℝ) - (2 : ℝ) • ∫ ω, B ω ∂μ + ∫ ω, B ω * B ω ∂μ) =
        ∫ ω, B ω ∂μ - ∫ ω, B ω * B ω ∂μ := by ext i j; simp; ring
    exact h1B_pos.trans (sub_nonneg.mp (hsub ▸ sub_nonneg.mpr hB_mean))
  have hphi1 : markovOp μ B 1 = ∫ ω, B ω * B ω ∂μ := by simp [markovOp_def]
  exact hphi1 ▸ hB_mean.trans hB1

/-- Under `hB_mean`, every iterate satisfies `(markovOp μ B)^[m] 1 ≤ 1`. -/
theorem iterate_markovOp_one_le_one_of_mean [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (m : ℕ) :
    (markovOp μ B)^[m] 1 ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_markovOp_succ']
    exact (iterate_markovOp_mono_of_int2 hB_meas hB_symm hB_int2 m
      (markovOp_one_le_one_of_mean hB_meas hB_symm hB_int2 hB_mean)).trans ih

private theorem integral_one_sub_sq_le [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) :
    ∫ ω, (1 - B ω) * (1 - B ω) ∂μ ≤ 1 - markovOp μ B 1 := by
  rw [(integrable_and_integral_one_sub_mul_self hB_meas hB_int2).2]
  have hphi1 : markovOp μ B 1 = ∫ ω, B ω * B ω ∂μ := by simp [markovOp_def]
  rw [hphi1, ← sub_nonneg]
  have hdiff : ((1 : Matrix n n ℝ) - ∫ ω, B ω * B ω ∂μ) -
      ((1 : Matrix n n ℝ) - (2 : ℝ) • ∫ ω, B ω ∂μ + ∫ ω, B ω * B ω ∂μ) =
      (2 : ℝ) • (∫ ω, B ω ∂μ - ∫ ω, B ω * B ω ∂μ) := by ext i j; simp; ring
  exact hdiff ▸ smul_nonneg (by norm_num) (sub_nonneg.mpr hB_mean)

private theorem firstOrderDiff_iidSample_succ_of_lt [Fintype n] [DecidableEq n]
    (B : Ω → Matrix n n ℝ) {m k : ℕ} (hk : k < m) (ω : Fin (m + 1) → Ω) :
    firstOrderDiff (iidSample B (m + 1) ω) (m + 1) k =
      B (ω (Fin.last m)) * firstOrderDiff (iidSample B m (Fin.init ω)) m k := by
  rw [firstOrderDiff_succ_of_lt (iidSample B (m + 1) ω) hk,
    iidSample_of_lt B ω (Nat.lt_succ_self m)]
  congr 1
  simp only [firstOrderDiff_def, leaveOneOutProd_def]
  have hpref : ∀ r ≤ m,
      prefixProd (iidSample B (m + 1) ω) r = prefixProd (iidSample B m (Fin.init ω)) r :=
    fun r hr ↦ prefixProd_congr fun j hj ↦ by
      rw [iidSample_of_lt B ω (Nat.lt_succ_of_lt (lt_of_lt_of_le hj hr)),
        iidSample_of_lt B (Fin.init ω) (lt_of_lt_of_le hj hr)]; rfl
  have hsuff : suffixProd (iidSample B (m + 1) ω) m (k + 1) =
      suffixProd (iidSample B m (Fin.init ω)) m (k + 1) :=
    suffixProd_congr fun j _ hjm ↦ by
      rw [iidSample_of_lt B ω (Nat.lt_succ_of_lt hjm), iidSample_of_lt B (Fin.init ω) hjm]; rfl
  rw [hsuff, hpref k (Nat.le_of_lt hk), hpref m le_rfl]

private theorem firstOrderDiff_iidSample_succ_self [Fintype n] [DecidableEq n]
    (B : Ω → Matrix n n ℝ) (m : ℕ) (ω : Fin (m + 1) → Ω) :
    firstOrderDiff (iidSample B (m + 1) ω) (m + 1) m =
      (1 - B (ω (Fin.last m))) * iidProdMatrix B m (Fin.init ω) := by
  rw [firstOrderDiff_succ_self (iidSample B (m + 1) ω) m,
    iidSample_of_lt B ω (Nat.lt_succ_self m), iidProdMatrix_def]
  congr 1
  refine prefixProd_congr fun j hj ↦ ?_
  rw [iidSample_of_lt B ω (Nat.lt_succ_of_lt hj), iidSample_of_lt B (Fin.init ω) hj]; rfl

private theorem integrable_sum_firstOrderDiff_mul_transpose [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) (m : ℕ) :
    Integrable (fun ω : Fin m → Ω ↦ ∑ k ∈ Finset.range m,
      firstOrderDiff (iidSample B m ω) m k * (firstOrderDiff (iidSample B m ω) m k)ᵀ)
      (iidMeasure μ m) :=
  integrable_finsetSum (Finset.range m) fun k _ ↦
    integrable_mul_const_mul_transpose (measurable_firstOrderDiff_iidSample hB_meas m k)
      (measurable_firstOrderDiff_iidSample hB_meas m k)
      (integrable_norm_sq_firstOrderDiff_iidSample hB_meas hB_int2 m k)
      (integrable_norm_sq_firstOrderDiff_iidSample hB_meas hB_int2 m k) 1 |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [mul_one])

private theorem integrable_norm_sq_one_sub [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ) :
    Integrable (fun a ↦ ‖(1 : Matrix n n ℝ) - B a‖ ^ 2) μ := by
  refine ((integrable_const (2 : ℝ)).add (hB_int2.const_mul 2)).mono'
    ((measurable_const.sub hB_meas).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have h1 : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := norm_matrix_one_le
  have hle : ‖(1 : Matrix n n ℝ) - B a‖ ≤ 1 + ‖B a‖ := by
    linarith [norm_sub_le (1 : Matrix n n ℝ) (B a), h1]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [sq_nonneg (1 - ‖B a‖)]

private theorem integral_one_sub_conj_iterate_le [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Matrix n n ℝ}
    (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (m : ℕ)
    (hint_a : Integrable (fun a ↦ (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ) μ) :
    (∫ a, (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ ∂μ) ≤ 1 - markovOp μ B 1 := by
  have hm_le := iterate_markovOp_one_le_one_of_mean hB_meas hB_symm hB_int2 hB_mean m
  have hmono : (∫ a, (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ ∂μ) ≤
      ∫ a, (1 - B a) * (1 - B a) ∂μ := by
    rw [← sub_nonneg,
      ← integral_sub (integrable_and_integral_one_sub_mul_self hB_meas hB_int2).1 hint_a]
    refine integral_nonneg_of_forall μ fun a ↦ sub_nonneg.mpr ?_
    rw [transpose_sub, transpose_one, (hB_symm a).eq]
    have hconj := mul_le_mul_transpose_of_le hm_le (S := 1 - B a)
    rwa [mul_one, transpose_sub, transpose_one, (hB_symm a).eq] at hconj
  exact hmono.trans (integral_one_sub_sq_le hB_meas hB_int2 hB_mean)

/-- Second-order expectation bound under `hB_mean`:
`∫ ω, ∑ k < m, A_{m,k}(ω) A_{m,k}(ω)ᵀ ∂(iidMeasure μ m) ≤ 1 - (markovOp μ B)^[m] 1`. -/
theorem integral_sum_firstOrderDiff_mul_transpose_le_of_mean [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (m : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range m,
      firstOrderDiff (iidSample B m ω) m k * (firstOrderDiff (iidSample B m ω) m k)ᵀ
      ∂(iidMeasure μ m) ≤
      1 - (markovOp μ B)^[m] 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Q : (Fin m → Ω) → Matrix n n ℝ := fun ω' ↦ ∑ k ∈ Finset.range m,
      firstOrderDiff (iidSample B m ω') m k * (firstOrderDiff (iidSample B m ω') m k)ᵀ
    have hQm : Measurable Q := Finset.measurable_sum (Finset.range m) fun k _ ↦
      measurable_matrix_mul (measurable_firstOrderDiff_iidSample hB_meas m k)
        (measurable_matrix_transpose (measurable_firstOrderDiff_iidSample hB_meas m k))
    have hQ_int := integrable_sum_firstOrderDiff_mul_transpose hB_meas hB_int2 m
    have hW_int : Integrable (fun ω ↦ iidProdMatrix B m ω * (iidProdMatrix B m ω)ᵀ)
        (iidMeasure μ m) := by
      simpa only [mul_one] using integrable_iidProdMatrix_conj_of_int2 hB_meas hB_int2 m 1
    let g1 : Ω × (Fin m → Ω) → Matrix n n ℝ := fun p ↦ B p.1 * Q p.2 * (B p.1)ᵀ
    let g2 : Ω × (Fin m → Ω) → Matrix n n ℝ := fun p ↦
      ((1 : Matrix n n ℝ) - B p.1) * (iidProdMatrix B m p.2 * (iidProdMatrix B m p.2)ᵀ) *
        ((1 : Matrix n n ℝ) - B p.1)ᵀ
    have hg1_int : Integrable g1 (μ.prod (iidMeasure μ m)) := by
      refine (hB_int2.mul_prod hQ_int.norm).mono'
        (measurable_matrix_mul (measurable_matrix_mul (hB_meas.comp measurable_fst)
          (hQm.comp measurable_snd))
          (measurable_matrix_transpose (hB_meas.comp measurable_fst))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      refine (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_)
      rw [norm_transpose_eq]; ring
    have hg2_int : Integrable g2 (μ.prod (iidMeasure μ m)) := by
      have hm_prod := measurable_matrix_mul
        ((measurable_const : Measurable fun _ : Ω × (Fin m → Ω) ↦ (1 : Matrix n n ℝ)).sub
          (hB_meas.comp measurable_fst)) ((measurable_iidProdMatrix hB_meas m).comp measurable_snd)
      have hsq_prod : Integrable (fun p : Ω × (Fin m → Ω) ↦
          ‖((1 : Matrix n n ℝ) - B p.1) * iidProdMatrix B m p.2‖ ^ 2)
          (μ.prod (iidMeasure μ m)) := by
        refine ((integrable_norm_sq_one_sub hB_meas hB_int2).mul_prod
          (integrable_norm_sq_iidProdMatrix hB_meas hB_int2 m)).mono'
          (hm_prod.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by ring)
      simpa [g2, transpose_mul, mul_assoc] using
        integrable_mul_const_mul_transpose hm_prod hm_prod hsq_prod hsq_prod 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) (Fin.last m)
    have hdecomp :
        (fun ω : Fin (m + 1) → Ω ↦ ∑ k ∈ Finset.range (m + 1),
          firstOrderDiff (iidSample B (m + 1) ω) (m + 1) k *
            (firstOrderDiff (iidSample B (m + 1) ω) (m + 1) k)ᵀ) =
        fun ω ↦ g1 (e ω) + g2 (e ω) := by
      funext ω; rw [Finset.sum_range_succ]; congr 1
      · have hsum : (∑ k ∈ Finset.range m, firstOrderDiff (iidSample B (m + 1) ω) (m + 1) k *
            (firstOrderDiff (iidSample B (m + 1) ω) (m + 1) k)ᵀ) =
            ∑ k ∈ Finset.range m, B (ω (Fin.last m)) *
              (firstOrderDiff (iidSample B m (Fin.init ω)) m k *
                (firstOrderDiff (iidSample B m (Fin.init ω)) m k)ᵀ) * (B (ω (Fin.last m)))ᵀ :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [firstOrderDiff_iidSample_succ_of_lt B (Finset.mem_range.mp hk), transpose_mul]
            simp only [mul_assoc]
        rw [hsum, ← Finset.sum_mul, ← Finset.mul_sum]; simp [g1, Q, e]
      · rw [firstOrderDiff_iidSample_succ_self, transpose_mul]; simp [g2, e, mul_assoc]
    rw [hdecomp, (measurePreserving_piFinSuccAbove_last μ m).integral_comp' (fun p ↦ g1 p + g2 p),
      integral_add hg1_int hg2_int, MeasureTheory.integral_prod g1 hg1_int,
      MeasureTheory.integral_prod g2 hg2_int]
    have hI1 : (∫ a, (∫ ω', g1 (a, ω') ∂(iidMeasure μ m)) ∂μ) =
        markovOp μ B (∫ ω', Q ω' ∂(iidMeasure μ m)) := by
      rw [markovOp_eq_integral_mul_transpose μ hB_symm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦
        integral_sandwichCLM _ (B a) (B a)ᵀ hQ_int)
    have hI2 : (∫ a, (∫ ω', g2 (a, ω') ∂(iidMeasure μ m)) ∂μ) =
        ∫ a, (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ ∂μ := by
      rw [iterate_markovOp_eq_integral_iidProdMatrix_of_int2 hB_meas hB_symm hB_int2 m 1]
      simp_rw [mul_one]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦
        integral_sandwichCLM _ (1 - B a) (1 - B a)ᵀ hW_int)
    rw [hI1, hI2]
    have hle1 : markovOp μ B (∫ ω', Q ω' ∂(iidMeasure μ m)) ≤
        markovOp μ B 1 - (markovOp μ B)^[m + 1] 1 := by
      have hm1 := markovOp_mono_of_int2 hB_meas hB_symm hB_int2 ih
      rwa [markovOp_sub_of_int2 hB_meas hB_int2, ← iterate_markovOp_succ] at hm1
    have hint_a : Integrable (fun a ↦ (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ) μ := by
      have hcomm : (fun a ↦ (1 - B a) * ((markovOp μ B)^[m] 1) * (1 - B a)ᵀ) =
          fun a ↦ ∫ ω', g2 (a, ω') ∂(iidMeasure μ m) := funext fun a ↦ by
        rw [iterate_markovOp_eq_integral_iidProdMatrix_of_int2 hB_meas hB_symm hB_int2 m 1]
        simp_rw [mul_one]
        exact (integral_sandwichCLM _ (1 - B a) (1 - B a)ᵀ hW_int).symm
      exact hcomm ▸ hg2_int.integral_prod_left
    have hle2 := integral_one_sub_conj_iterate_le hB_meas hB_symm hB_int2 hB_mean m hint_a
    exact (by abel : (markovOp μ B 1 - (markovOp μ B)^[m + 1] 1) + (1 - markovOp μ B 1) =
      1 - (markovOp μ B)^[m + 1] 1) ▸ add_le_add hle1 hle2

/-! ### 5. Headline Mean-Contraction Markov Operator Drift Bounds -/

/-- **Loewner drift bound under mean contraction**:
`0 ≤ (markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1` and
`(markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1 ≤ (2 / (T + 1 : ℝ)) • (1 : Matrix n n ℝ)`. -/
theorem iterate_markovOp_one_sub_succ_le_of_mean [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (T : ℕ) :
    0 ≤ (markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1 ∧
      (markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1 ≤
        (2 / (T + 1 : ℝ)) • (1 : Matrix n n ℝ) := by
  refine ⟨?_, ?_⟩
  · have hT := iterate_markovOp_nonneg μ hB_symm T
      (sub_nonneg.mpr (markovOp_one_le_one_of_mean hB_meas hB_symm hB_int2 hB_mean))
    rwa [iterate_markovOp_sub_of_int2 hB_meas hB_int2, ← iterate_markovOp_succ'] at hT
  · rw [leaveOneOut_identity_of_int2 hB_meas hB_symm hB_int2 T 1]
    let ν := iidMeasure μ (T + 1)
    have hint1 := integrable_prefixProd_mul_sum_firstOrderDiff_add hB_meas hB_int2 T
    have hint2 := integrable_sum_firstOrderDiff_mul_transpose hB_meas hB_int2 (T + 1)
    have heq :
        (fun ω ↦ ∑ k ∈ Finset.range (T + 1),
          (iidLeaveOneOutMatrix B T ω k * 1 * (iidLeaveOneOutMatrix B T ω k)ᵀ -
            iidProdMatrix B (T + 1) ω * 1 * (iidProdMatrix B (T + 1) ω)ᵀ)) =
        fun ω ↦ (iidProdMatrix B (T + 1) ω *
            (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k)ᵀ +
            (∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k) *
              (iidProdMatrix B (T + 1) ω)ᵀ) +
          ∑ k ∈ Finset.range (T + 1), firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k *
            (firstOrderDiff (iidSample B (T + 1) ω) (T + 1) k)ᵀ := by
      funext ω; simp only [iidLeaveOneOutMatrix_def, iidProdMatrix_def]
      simpa only [mul_one] using
        sum_leaveOneOut_conj_sub_eq_decomposition_succ (iidSample B (T + 1) ω) 1 T
    have hle1 :=
      integral_prefixProd_mul_sum_firstOrderDiff_add_le_one hB_meas hB_symm hB_int2 hB_mean T
    have hle2 := (integral_sum_firstOrderDiff_mul_transpose_le_of_mean
      hB_meas hB_symm hB_int2 hB_mean (T + 1)).trans
      (sub_le_self 1 (iterate_markovOp_nonneg μ hB_symm (T + 1) PosSemidef.one.nonneg))
    have hint_le : (∫ ω, ∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * 1 * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * 1 * (iidProdMatrix B (T + 1) ω)ᵀ) ∂ν) ≤
        (2 : ℝ) • (1 : Matrix n n ℝ) := by
      rw [heq, integral_add hint1 hint2, ← one_add_one_eq_two, add_smul, one_smul]
      exact add_le_add hle1 hle2
    refine (smul_le_smul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    rw [smul_smul, one_div_mul_eq_div]

/-- **Spectral-norm drift bound on the identity under mean contraction**:
`‖(markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1‖ ≤ 2 / (T + 1 : ℝ)`. -/
theorem norm_iterate_markovOp_one_sub_succ_le_of_mean [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ) (T : ℕ) :
    ‖(markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1‖ ≤ 2 / (T + 1 : ℝ) := by
  have ⟨h0, hle⟩ :=
    iterate_markovOp_one_sub_succ_le_of_mean hB_meas hB_symm hB_int2 hB_mean T
  exact (norm_le_iff_le_smul_one_of_nonneg h0 (by positivity)).mpr hle

/-- **General operator-norm decay bound under mean contraction**:
if `0 ≤ M`, `0 ≤ c`, and `M ≤ c • (1 - markovOp μ B 1)`, then
`‖(markovOp μ B)^[T] M‖ ≤ (2 / (T + 1 : ℝ)) * c`. -/
theorem norm_iterate_markovOp_le_of_le_smul_one_sub_of_mean [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (hB_symm : ∀ ω, (B ω).IsSymm)
    (hB_int2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ)
    (hB_mean : ∫ ω, B ω * B ω ∂μ ≤ ∫ ω, B ω ∂μ)
    {M : Matrix n n ℝ} (hM_pos : 0 ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hM_le : M ≤ c • (1 - markovOp μ B 1)) (T : ℕ) :
    ‖(markovOp μ B)^[T] M‖ ≤ (2 / (T + 1 : ℝ)) * c := by
  have hMT_pos : 0 ≤ (markovOp μ B)^[T] M := iterate_markovOp_nonneg μ hB_symm T hM_pos
  have hmono := iterate_markovOp_mono_of_int2 hB_meas hB_symm hB_int2 T hM_le
  rw [iterate_markovOp_smul, iterate_markovOp_sub_of_int2 hB_meas hB_int2,
    ← iterate_markovOp_succ'] at hmono
  have ⟨_, h1_le⟩ :=
    iterate_markovOp_one_sub_succ_le_of_mean hB_meas hB_symm hB_int2 hB_mean T
  have hsmul : c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1) ≤
      ((2 / (T + 1 : ℝ)) * c) • (1 : Matrix n n ℝ) :=
    (smul_le_smul_of_nonneg_left h1_le hc).trans_eq (by rw [smul_smul, mul_comm])
  exact (norm_le_iff_le_smul_one_of_nonneg hMT_pos (by positivity)).mpr (hmono.trans hsmul)

end Papers.arxiv_2606_29593
