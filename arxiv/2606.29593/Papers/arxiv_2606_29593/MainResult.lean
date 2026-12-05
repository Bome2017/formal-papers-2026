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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_29593.DeterministicBound

/-!
# Main Operator Norm Bound for the Symmetric Markov Operator

This module formalizes the symmetric Markov operator `Φ(X) = 𝔼[B X B]` associated with a random
positive contraction `B`, its product representation via independent and identically distributed
copies `B_1, B_2, …`, the leave-one-out identity for `Φ^T - Φ^{T+1}`, and the main operator-norm
convergence rate `‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)` from `arXiv:2606.29593v1` (Section 3).

## Main declarations

* `Papers.arxiv_2606_29593.markovOp`: The symmetric Markov operator `Φ(X) = ∫ ω, B ω * X * B ω ∂μ`
  acting on `Matrix n n ℝ`, together with linearity (`markovOp_zero`, `markovOp_add`,
  `markovOp_sub`, `markovOp_smul`), symmetry preservation (`markovOp_isSymm`,
  `iterate_markovOp_isSymm`), and Loewner positivity / monotonicity (`markovOp_nonneg`,
  `markovOp_mono`, `iterate_markovOp_nonneg`, `iterate_markovOp_mono`).
* `Papers.arxiv_2606_29593.iidMeasure`, `Papers.arxiv_2606_29593.iidSample`,
  `Papers.arxiv_2606_29593.iidProdMatrix`, and
  `Papers.arxiv_2606_29593.iidLeaveOneOutMatrix`: Canonical product-measure space
  `(Fin m → Ω, μ^m)` for `m` independent copies of `B`, full ordered product `W_T`, and
  leave-one-out products `O_t`.
* `Papers.arxiv_2606_29593.iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth`: Structural identity
  showing that omitting the `t`-th factor yields the `T`-step ordered product on the punctured tuple
  `t.removeNth ω`.
* `Papers.arxiv_2606_29593.iterate_markovOp_eq_integral_iidProdMatrix` and
  `Papers.arxiv_2606_29593.iterate_markovOp_eq_integral_prefixProd_of_iid`: Product representation
  `Φ^T(X) = 𝔼[W_T X W_Tᵀ]` both on the canonical product space and for any i.i.d. sequence on an
  arbitrary probability space.
* `Papers.arxiv_2606_29593.integral_iidLeaveOneOutMatrix_eq_iterate_markovOp`,
  `Papers.arxiv_2606_29593.leaveOneOut_identity`, and
  `Papers.arxiv_2606_29593.leaveOneOut_identity_of_iid`: Leave-one-out expectation identity
  `(Φ^T - Φ^{T+1})(X) = (1 / (T + 1)) 𝔼[∑_{t=1}^{T+1} (O_t X O_tᵀ - W_{T+1} X W_{T+1}ᵀ)]`.
* `Papers.arxiv_2606_29593.norm_iterate_markovOp_sub_succ_le` and
  `Papers.arxiv_2606_29593.opToOpNorm_iterate_markovOp_sub_succ_le`: Main operator-norm bounds
  `‖(Φ^T - Φ^{T+1})(X)‖ ≤ (3 / (T + 1)) * ‖X‖` for symmetric `X` and
  `‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)`.

## Source correspondence

* Section 3 (`ai-result.tex`, lines 5–17; `ai-paper.tex`, lines 178–203): Theorem 3.1
  (`\label{thm:main}`, main operator-to-operator norm bound for `Φ^T - Φ^{T+1}`).
* Section 3 (`ai-paper.tex`, lines 95–123): Lemma 3.1 (`\label{lem:iterates}`, product
  representation of `Φ^T`).
* Section 3 (`ai-paper.tex`, lines 127–154): Lemma 3.2 (`\label{lem:loo}`, leave-one-out identity).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Matrix ProbabilityTheory Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29593

variable {n Ω Ω' : Type*}

/-! ### 1. Measurability, integrability, and Loewner positivity of matrix Bochner integrals -/

section MatrixIntegralPrelims

variable [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- Matrix transpose as a continuous linear equivalence on `Matrix n n ℝ`. -/
private noncomputable def transposeCLE : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toContinuousLinearEquiv

/-- The Bochner integral of a matrix-valued function commutes with matrix transposition. -/
theorem transpose_integral (μ : Measure Ω) (f : Ω → Matrix n n ℝ) :
    (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ :=
  (transposeCLE.integral_comp_comm f).symm

/-- If `f ω` is symmetric for every `ω`, then `∫ ω, f ω ∂μ` is symmetric. -/
theorem isSymm_integral (μ : Measure Ω) {f : Ω → Matrix n n ℝ} (hf : ∀ ω, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  rw [IsSymm, transpose_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (hf ω).eq

/-- The quadratic-form evaluation functional `A ↦ star x ⬝ᵥ (A *ᵥ x)` as a continuous linear map
on `Matrix n n ℝ`. -/
private noncomputable def quadFormCLM (x : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star x ⬝ᵥ (A *ᵥ x)
      map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [smul_mulVec, dotProduct_smul] }

/-- If `0 ≤ f ω` in the Loewner partial order for every `ω`, then `0 ≤ ∫ ω, f ω ∂μ`. -/
theorem integral_nonneg_of_forall (μ : Measure Ω) {f : Ω → Matrix n n ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ ∫ ω, f ω ∂μ := by
  by_cases hint : Integrable f μ
  · rw [nonneg_iff_posSemidef]
    have hsymm : (∫ ω, f ω ∂μ).IsSymm :=
      isSymm_integral μ fun ω ↦ (hf ω).posSemidef.isHermitian.isSymm
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    change 0 ≤ quadFormCLM x (∫ ω, f ω ∂μ)
    rw [← (quadFormCLM x).integral_comp_comm hint]
    exact integral_nonneg fun ω ↦ (hf ω).posSemidef.dotProduct_mulVec_nonneg x
  · rw [integral_undef hint]

/-- Congruence `Y ↦ A * Y * B` as a continuous linear map on `Matrix n n ℝ`. -/
private noncomputable def mulMulCLM (A B : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ A * Y * B
      map_add' := fun Y Z ↦ by noncomm_ring
      map_smul' := fun c Y ↦ by simp }

@[simp]
private theorem mulMulCLM_apply (A B Y : Matrix n n ℝ) :
    mulMulCLM A B Y = A * Y * B :=
  rfl

omit [DecidableEq n] in
/-- Matrix multiplication `(A, B) ↦ A * B` is measurable on `Matrix n n ℝ`. -/
private theorem measurable_matrix_mul {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix n n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (hf.eval_matrix).mul (hg.eval_matrix)

omit [Fintype n] [DecidableEq n] in
/-- Matrix transposition `x ↦ (f x)ᵀ` is measurable on `Matrix n n ℝ`. -/
private theorem measurable_matrix_transpose {α : Type*} [MeasurableSpace α]
    {f : α → Matrix n n ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᵀ) := by
  rw [Matrix.measurable_iff]
  intro i j
  exact hf.eval_matrix

/-- On a finite measure space, any measurable matrix-valued function uniformly bounded in norm is
Bochner integrable. -/
private theorem integrable_of_measurable_of_norm_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → Matrix n n ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private theorem norm_transpose_eq (A : Matrix n n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, norm_star]

end MatrixIntegralPrelims

/-! ### 2. The Symmetric Markov Operator `markovOp` (`Φ(X) = 𝔼[B X B]`) -/

section MarkovOp

variable [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- The symmetric Markov operator `Φ(X) = 𝔼[B X B] = ∫ ω, B ω * X * B ω ∂μ` on `Matrix n n ℝ`
associated with a measure `μ : Measure Ω` and a random matrix `B : Ω → Matrix n n ℝ`. -/
noncomputable def markovOp (μ : Measure Ω) (B : Ω → Matrix n n ℝ)
    (X : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ ω, B ω * X * B ω ∂μ

theorem markovOp_def (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (X : Matrix n n ℝ) :
    markovOp μ B X = ∫ ω, B ω * X * B ω ∂μ :=
  rfl

/-- When `B ω` is symmetric for every `ω`, `markovOp μ B X = ∫ ω, B ω * X * (B ω)ᵀ ∂μ`. -/
theorem markovOp_eq_integral_mul_transpose (μ : Measure Ω) {B : Ω → Matrix n n ℝ}
    (hB : ∀ ω, (B ω).IsSymm) (X : Matrix n n ℝ) :
    markovOp μ B X = ∫ ω, B ω * X * (B ω)ᵀ ∂μ := by
  unfold markovOp
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp
  rw [(hB ω).eq]

@[simp]
theorem markovOp_zero (μ : Measure Ω) (B : Ω → Matrix n n ℝ) :
    markovOp μ B (0 : Matrix n n ℝ) = 0 := by
  simp [markovOp]

theorem markovOp_smul (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (c : ℝ) (X : Matrix n n ℝ) :
    markovOp μ B (c • X) = c • markovOp μ B X := by
  unfold markovOp
  simp_rw [mul_smul_comm, smul_mul_assoc, integral_smul]

/-- For a measurable random positive contraction `B` on a finite measure space, the integrand
`ω ↦ B ω * X * B ω` is Bochner integrable for every matrix `X`. -/
theorem integrable_markovOp_integrand {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ B ω * X * B ω) μ := by
  refine integrable_of_measurable_of_norm_le
    (measurable_matrix_mul (measurable_matrix_mul hB_meas measurable_const) hB_meas)
    (C := ‖X‖) fun ω ↦ ?_
  have h1 : ‖B ω‖ ≤ 1 := (hB ω).norm_le_one
  calc
    ‖B ω * X * B ω‖ ≤ ‖B ω * X‖ * ‖B ω‖ := norm_mul_le _ _
    _ ≤ ‖B ω‖ * ‖X‖ * ‖B ω‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem markovOp_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (X Y : Matrix n n ℝ) :
    markovOp μ B (X + Y) = markovOp μ B X + markovOp μ B Y := by
  unfold markovOp
  have heq : (fun ω ↦ B ω * (X + Y) * B ω) =
      fun ω ↦ B ω * X * B ω + B ω * Y * B ω := by
    ext ω
    noncomm_ring
  rw [heq, integral_add (integrable_markovOp_integrand hB_meas hB X)
    (integrable_markovOp_integrand hB_meas hB Y)]

theorem markovOp_sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (X Y : Matrix n n ℝ) :
    markovOp μ B (X - Y) = markovOp μ B X - markovOp μ B Y := by
  unfold markovOp
  have heq : (fun ω ↦ B ω * (X - Y) * B ω) =
      fun ω ↦ B ω * X * B ω - B ω * Y * B ω := by
    ext ω
    noncomm_ring
  rw [heq, integral_sub (integrable_markovOp_integrand hB_meas hB X)
    (integrable_markovOp_integrand hB_meas hB Y)]

/-- If `B ω` is symmetric for every `ω` and `X` is symmetric, then `markovOp μ B X` is symmetric. -/
theorem markovOp_isSymm (μ : Measure Ω) {B : Ω → Matrix n n ℝ} (hB : ∀ ω, (B ω).IsSymm)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (markovOp μ B X).IsSymm := by
  refine isSymm_integral μ fun ω ↦ ?_
  rw [IsSymm, transpose_mul, transpose_mul, (hB ω).eq, hX.eq, mul_assoc]

/-- Loewner positivity of `markovOp`: if `B ω` is symmetric for all `ω` and `0 ≤ X`, then
`0 ≤ markovOp μ B X`. -/
theorem markovOp_nonneg (μ : Measure Ω) {B : Ω → Matrix n n ℝ} (hB : ∀ ω, (B ω).IsSymm)
    {X : Matrix n n ℝ} (hX : 0 ≤ X) :
    0 ≤ markovOp μ B X := by
  rw [markovOp_eq_integral_mul_transpose μ hB X]
  refine integral_nonneg_of_forall μ fun ω ↦ ?_
  simpa using mul_le_mul_transpose_of_le hX (S := B ω)

/-- Loewner monotonicity of `markovOp`: if `M ≤ N`, then `markovOp μ B M ≤ markovOp μ B N`. -/
theorem markovOp_mono {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) {M N : Matrix n n ℝ} (hMN : M ≤ N) :
    markovOp μ B M ≤ markovOp μ B N := by
  rw [← sub_nonneg, ← markovOp_sub hB_meas hB N M]
  exact markovOp_nonneg μ (fun ω ↦ (hB ω).isSymm) (sub_nonneg.mpr hMN)

@[simp]
theorem iterate_markovOp_zero (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[0] X = X :=
  rfl

theorem iterate_markovOp_succ (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (T : ℕ)
    (X : Matrix n n ℝ) :
    (markovOp μ B)^[T + 1] X = markovOp μ B ((markovOp μ B)^[T] X) :=
  Function.iterate_succ_apply' (markovOp μ B) T X

theorem iterate_markovOp_succ' (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (T : ℕ)
    (X : Matrix n n ℝ) :
    (markovOp μ B)^[T + 1] X = (markovOp μ B)^[T] (markovOp μ B X) :=
  Function.iterate_succ_apply (markovOp μ B) T X

@[simp]
theorem iterate_markovOp_zero_right (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (T : ℕ) :
    (markovOp μ B)^[T] (0 : Matrix n n ℝ) = 0 := by
  induction T with
  | zero => rfl
  | succ T ih => rw [iterate_markovOp_succ, ih, markovOp_zero]

theorem iterate_markovOp_smul (μ : Measure Ω) (B : Ω → Matrix n n ℝ) (T : ℕ) (c : ℝ)
    (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] (c • X) = c • (markovOp μ B)^[T] X := by
  induction T with
  | zero => rfl
  | succ T ih => rw [iterate_markovOp_succ, ih, markovOp_smul, iterate_markovOp_succ]

theorem iterate_markovOp_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X Y : Matrix n n ℝ) :
    (markovOp μ B)^[T] (X + Y) = (markovOp μ B)^[T] X + (markovOp μ B)^[T] Y := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterate_markovOp_succ, ih, markovOp_add hB_meas hB,
      iterate_markovOp_succ, iterate_markovOp_succ]

theorem iterate_markovOp_sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X Y : Matrix n n ℝ) :
    (markovOp μ B)^[T] (X - Y) = (markovOp μ B)^[T] X - (markovOp μ B)^[T] Y := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterate_markovOp_succ, ih, markovOp_sub hB_meas hB,
      iterate_markovOp_succ, iterate_markovOp_succ]

theorem iterate_markovOp_isSymm (μ : Measure Ω) {B : Ω → Matrix n n ℝ} (hB : ∀ ω, (B ω).IsSymm)
    (T : ℕ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ((markovOp μ B)^[T] X).IsSymm := by
  induction T with
  | zero => exact hX
  | succ T ih =>
    rw [iterate_markovOp_succ]
    exact markovOp_isSymm μ hB ih

theorem iterate_markovOp_nonneg (μ : Measure Ω) {B : Ω → Matrix n n ℝ} (hB : ∀ ω, (B ω).IsSymm)
    (T : ℕ) {X : Matrix n n ℝ} (hX : 0 ≤ X) :
    0 ≤ (markovOp μ B)^[T] X := by
  induction T with
  | zero => exact hX
  | succ T ih =>
    rw [iterate_markovOp_succ]
    exact markovOp_nonneg μ hB ih

theorem iterate_markovOp_mono {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) {M N : Matrix n n ℝ} (hMN : M ≤ N) :
    (markovOp μ B)^[T] M ≤ (markovOp μ B)^[T] N := by
  induction T with
  | zero => exact hMN
  | succ T ih =>
    rw [iterate_markovOp_succ, iterate_markovOp_succ]
    exact markovOp_mono hB_meas hB ih

end MarkovOp

/-! ### 3. Canonical i.i.d. Product Space and Product Representation of `Φ^T` -/

section ProductRepresentation

/-- The canonical product measure `μ^m` on `Fin m → Ω` modeling `m` independent draws from `μ`. -/
noncomputable def iidMeasure [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) :
    Measure (Fin m → Ω) :=
  Measure.pi fun _ : Fin m ↦ μ

theorem iidMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) :
    iidMeasure μ m = Measure.pi fun _ : Fin m ↦ μ :=
  rfl

instance [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (m : ℕ) :
    SigmaFinite (iidMeasure μ m) := by
  unfold iidMeasure
  infer_instance

instance [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ) :
    IsFiniteMeasure (iidMeasure μ m) := by
  unfold iidMeasure
  infer_instance

instance [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (iidMeasure μ m) := by
  unfold iidMeasure
  infer_instance

/-- The `ℕ`-indexed sequence of matrices sampled from a finite tuple `ω : Fin m → Ω` via `B`,
padded by the identity matrix `1` for indices `k ≥ m`. -/
def iidSample [DecidableEq n] (B : Ω → Matrix n n ℝ) (m : ℕ) (ω : Fin m → Ω) (k : ℕ) :
    Matrix n n ℝ :=
  if h : k < m then B (ω ⟨k, h⟩) else 1

theorem iidSample_def [DecidableEq n] (B : Ω → Matrix n n ℝ) (m : ℕ) (ω : Fin m → Ω) (k : ℕ) :
    iidSample B m ω k = if h : k < m then B (ω ⟨k, h⟩) else 1 :=
  rfl

theorem iidSample_of_lt [DecidableEq n] (B : Ω → Matrix n n ℝ) {m k : ℕ} (ω : Fin m → Ω)
    (hk : k < m) :
    iidSample B m ω k = B (ω ⟨k, hk⟩) := by
  simp [iidSample, hk]

theorem iidSample_of_le [DecidableEq n] (B : Ω → Matrix n n ℝ) {m k : ℕ} (ω : Fin m → Ω)
    (hk : m ≤ k) :
    iidSample B m ω k = 1 := by
  have hnot : ¬ k < m := Nat.not_lt.mpr hk
  simp [iidSample, hnot]

/-- Every sampled matrix `iidSample B m ω k` is a positive contraction whenever `B` takes values in
positive contractions. -/
theorem isPositiveContraction_iidSample [DecidableEq n] {B : Ω → Matrix n n ℝ}
    (hB : ∀ ω, IsPositiveContraction (B ω)) (m : ℕ) (ω : Fin m → Ω) (k : ℕ) :
    IsPositiveContraction (iidSample B m ω k) := by
  unfold iidSample
  split_ifs with h
  · exact hB (ω ⟨k, h⟩)
  · exact isPositiveContraction_one

variable [Fintype n] [DecidableEq n]

/-- The canonical descending ordered product matrix `W_T(ω) = B(ω_{T-1}) ⋯ B(ω_0)`
on `Fin T → Ω`. -/
def iidProdMatrix (B : Ω → Matrix n n ℝ) (T : ℕ) (ω : Fin T → Ω) : Matrix n n ℝ :=
  prefixProd (iidSample B T ω) T

theorem iidProdMatrix_def (B : Ω → Matrix n n ℝ) (T : ℕ) (ω : Fin T → Ω) :
    iidProdMatrix B T ω = prefixProd (iidSample B T ω) T :=
  rfl

@[simp]
theorem iidProdMatrix_zero (B : Ω → Matrix n n ℝ) (ω : Fin 0 → Ω) :
    iidProdMatrix B 0 ω = 1 :=
  rfl

/-- Shift identity for `suffixProd`: shifting both endpoints by `1` shifts the underlying sequence
by `1`. -/
private theorem suffixProd_succ_succ {R : Type*} [Ring R] (G : ℕ → Matrix n n R) (m k : ℕ) :
    suffixProd G (m + 1) (k + 1) = suffixProd (fun j ↦ G (j + 1)) m k := by
  induction m with
  | zero =>
    rw [suffixProd_of_le G (Nat.le_add_left 1 k), suffixProd_zero_left]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · have hk1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
      rw [suffixProd_succ_of_le G hk1, suffixProd_succ_of_le (fun j ↦ G (j + 1)) hkm, ih]
    · have hgt : m + 1 ≤ k := Nat.gt_of_not_le hkm
      have hgt1 : m + 2 ≤ k + 1 := Nat.succ_le_succ hgt
      rw [suffixProd_of_le G hgt1, suffixProd_of_le (fun j ↦ G (j + 1)) hgt]

/-- Deterministic identity expressing `leaveOneOutProd G (T + 1) k` (for `k < T + 1`) as the
length-`T` `prefixProd` of the punctured sequence `j ↦ if j < k then G j else G (j + 1)`. -/
theorem leaveOneOutProd_eq_prefixProd_of_lt {R : Type*} [Ring R] (G : ℕ → Matrix n n R)
    {T k : ℕ} (hk : k < T + 1) :
    leaveOneOutProd G (T + 1) k =
      prefixProd (fun j ↦ if j < k then G j else G (j + 1)) T := by
  let H : ℕ → Matrix n n R := fun j ↦ if j < k then G j else G (j + 1)
  have hkT : k ≤ T := Nat.lt_succ_iff.mp hk
  rw [leaveOneOutProd_def, ← suffixProd_mul_prefixProd H hkT, suffixProd_succ_succ]
  congr 1
  · refine suffixProd_congr fun j hkj _ ↦ ?_
    have hnot : ¬ j < k := Nat.not_lt.mpr hkj
    simp [H, hnot]
  · refine prefixProd_congr fun j hjk ↦ ?_
    simp [H, hjk]

/-- The canonical leave-one-out product matrix
`O_k(ω) = leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k` on `Fin (T + 1) → Ω`. -/
def iidLeaveOneOutMatrix (B : Ω → Matrix n n ℝ) (T : ℕ) (ω : Fin (T + 1) → Ω) (k : ℕ) :
    Matrix n n ℝ :=
  leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k

theorem iidLeaveOneOutMatrix_def (B : Ω → Matrix n n ℝ) (T : ℕ) (ω : Fin (T + 1) → Ω) (k : ℕ) :
    iidLeaveOneOutMatrix B T ω k = leaveOneOutProd (iidSample B (T + 1) ω) (T + 1) k :=
  rfl

/-- Omitting the `t`-th factor (`t : Fin (T + 1)`) from the `(T + 1)`-tuple `ω` yields the
`T`-factor product matrix on the punctured tuple `t.removeNth ω`. -/
theorem iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth (B : Ω → Matrix n n ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Ω) (t : Fin (T + 1)) :
    iidLeaveOneOutMatrix B T ω t.val = iidProdMatrix B T (t.removeNth ω) := by
  rw [iidLeaveOneOutMatrix_def, leaveOneOutProd_eq_prefixProd_of_lt _ t.isLt, iidProdMatrix_def]
  refine prefixProd_congr fun j hj ↦ ?_
  rw [iidSample_of_lt B (t.removeNth ω) hj]
  split_ifs with hjt
  · rw [iidSample_of_lt B ω (Nat.lt_succ_of_lt hj)]
    have hcast : (⟨j, hj⟩ : Fin T).castSucc < t := hjt
    simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt t ⟨j, hj⟩ hcast]
  · rw [iidSample_of_lt B ω (Nat.succ_lt_succ hj)]
    have hle : t ≤ (⟨j, hj⟩ : Fin T).castSucc := not_lt.mp hjt
    simp [Fin.removeNth, Fin.succAbove_of_le_castSucc t ⟨j, hj⟩ hle]

/-- Stepwise recurrence for `iidProdMatrix`:
`iidProdMatrix B (T + 1) ω = B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω)`. -/
theorem iidProdMatrix_succ (B : Ω → Matrix n n ℝ) (T : ℕ) (ω : Fin (T + 1) → Ω) :
    iidProdMatrix B (T + 1) ω =
      B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω) := by
  rw [iidProdMatrix_def, prefixProd_succ, iidSample_of_lt B ω (Nat.lt_succ_self T)]
  congr 1
  have hloo := iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth B T ω (Fin.last T)
  simpa [iidLeaveOneOutMatrix_def, leaveOneOutProd_def, Fin.val_last,
    suffixProd_self, one_mul] using hloo

theorem norm_iidProdMatrix_le_one {B : Ω → Matrix n n ℝ}
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (ω : Fin T → Ω) :
    ‖iidProdMatrix B T ω‖ ≤ 1 :=
  norm_prefixProd_le_one fun k _ ↦ (isPositiveContraction_iidSample hB T ω k).norm_le_one

theorem norm_iidLeaveOneOutMatrix_le_one {B : Ω → Matrix n n ℝ}
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (ω : Fin (T + 1) → Ω) (k : ℕ) :
    ‖iidLeaveOneOutMatrix B T ω k‖ ≤ 1 := by
  rw [iidLeaveOneOutMatrix_def, leaveOneOutProd_def]
  calc
    ‖suffixProd (iidSample B (T + 1) ω) (T + 1) (k + 1) *
        prefixProd (iidSample B (T + 1) ω) k‖
      ≤ ‖suffixProd (iidSample B (T + 1) ω) (T + 1) (k + 1)‖ *
          ‖prefixProd (iidSample B (T + 1) ω) k‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by
      gcongr
      · exact norm_suffixProd_le_one fun j _ _ ↦
          (isPositiveContraction_iidSample hB (T + 1) ω j).norm_le_one
      · exact norm_prefixProd_le_one fun j _ ↦
          (isPositiveContraction_iidSample hB (T + 1) ω j).norm_le_one
    _ = 1 := mul_one 1

variable [MeasurableSpace Ω]

omit [Fintype n] in
theorem measurable_iidSample {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (m k : ℕ) :
    Measurable (fun ω : Fin m → Ω ↦ iidSample B m ω k) := by
  unfold iidSample
  split_ifs with h
  · exact hB_meas.comp (measurable_pi_apply (⟨k, h⟩ : Fin m))
  · exact measurable_const

theorem measurable_iidProdMatrix {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B) (T : ℕ) :
    Measurable (iidProdMatrix B T) := by
  unfold iidProdMatrix
  have haux : ∀ k, Measurable (fun ω : Fin T → Ω ↦ prefixProd (iidSample B T ω) k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [prefixProd_succ]
      exact measurable_matrix_mul (measurable_iidSample hB_meas T k) ih
  exact haux T

theorem measurable_iidLeaveOneOutMatrix {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (T k : ℕ) :
    Measurable (fun ω : Fin (T + 1) → Ω ↦ iidLeaveOneOutMatrix B T ω k) := by
  simp_rw [iidLeaveOneOutMatrix_def, leaveOneOutProd_def]
  have hpref : ∀ r, Measurable (fun ω : Fin (T + 1) → Ω ↦
      prefixProd (iidSample B (T + 1) ω) r) := by
    intro r
    induction r with
    | zero => exact measurable_const
    | succ r ih =>
      simp only [prefixProd_succ]
      exact measurable_matrix_mul (measurable_iidSample hB_meas (T + 1) r) ih
  have hsuff : ∀ m, Measurable (fun ω : Fin (T + 1) → Ω ↦
      suffixProd (iidSample B (T + 1) ω) m (k + 1)) := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      by_cases hkm : k + 1 ≤ m
      · simp only [suffixProd_succ_of_le _ hkm]
        exact measurable_matrix_mul (measurable_iidSample hB_meas (T + 1) m) ih
      · simp only [suffixProd_of_le _ (Nat.gt_of_not_le hkm)]
        exact measurable_const
  exact measurable_matrix_mul (hsuff (T + 1)) (hpref k)

theorem integrable_iidProdMatrix_conj {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ) (iidMeasure μ T) := by
  have hm := measurable_iidProdMatrix hB_meas T
  refine integrable_of_measurable_of_norm_le
    (measurable_matrix_mul (measurable_matrix_mul hm measurable_const)
      (measurable_matrix_transpose hm)) (C := ‖X‖) fun ω ↦ ?_
  have hW : ‖iidProdMatrix B T ω‖ ≤ 1 := norm_iidProdMatrix_le_one hB T ω
  calc
    ‖iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ‖
      ≤ ‖iidProdMatrix B T ω * X‖ * ‖(iidProdMatrix B T ω)ᵀ‖ := norm_mul_le _ _
    _ ≤ ‖iidProdMatrix B T ω‖ * ‖X‖ * ‖(iidProdMatrix B T ω)ᵀ‖ := by
      gcongr; exact norm_mul_le _ _
    _ = ‖iidProdMatrix B T ω‖ * ‖X‖ * ‖iidProdMatrix B T ω‖ := by rw [norm_transpose_eq]
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem integrable_iidLeaveOneOutMatrix_conj {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T k : ℕ) (X : Matrix n n ℝ) :
    Integrable (fun ω ↦ iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ)
      (iidMeasure μ (T + 1)) := by
  have hm := measurable_iidLeaveOneOutMatrix hB_meas T k
  refine integrable_of_measurable_of_norm_le
    (measurable_matrix_mul (measurable_matrix_mul hm measurable_const)
      (measurable_matrix_transpose hm)) (C := ‖X‖) fun ω ↦ ?_
  have hO : ‖iidLeaveOneOutMatrix B T ω k‖ ≤ 1 := norm_iidLeaveOneOutMatrix_le_one hB T ω k
  calc
    ‖iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ‖
      ≤ ‖iidLeaveOneOutMatrix B T ω k * X‖ * ‖(iidLeaveOneOutMatrix B T ω k)ᵀ‖ := norm_mul_le _ _
    _ ≤ ‖iidLeaveOneOutMatrix B T ω k‖ * ‖X‖ * ‖(iidLeaveOneOutMatrix B T ω k)ᵀ‖ := by
      gcongr; exact norm_mul_le _ _
    _ = ‖iidLeaveOneOutMatrix B T ω k‖ * ‖X‖ * ‖iidLeaveOneOutMatrix B T ω k‖ := by
      rw [norm_transpose_eq]
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

/-- **Product representation of `Φ^T`** on the canonical product probability space:
`(markovOp μ B)^[T] X = ∫ ω, W_T(ω) * X * W_T(ω)ᵀ ∂(iidMeasure μ T)`. -/
theorem iterate_markovOp_eq_integral_iidProdMatrix {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X =
      ∫ ω, iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ ∂(iidMeasure μ T) := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    rw [iterate_markovOp_succ, markovOp_eq_integral_mul_transpose μ (fun ω ↦ (hB ω).isSymm), ih]
    have hintT := integrable_iidProdMatrix_conj (μ := μ) hB_meas hB T X
    have hstep1 :
        (∫ a, B a * (∫ ω', iidProdMatrix B T ω' * X * (iidProdMatrix B T ω')ᵀ
          ∂(iidMeasure μ T)) * (B a)ᵀ ∂μ) =
        ∫ a, (∫ ω', (B a * iidProdMatrix B T ω') * X * (B a * iidProdMatrix B T ω')ᵀ
          ∂(iidMeasure μ T)) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      dsimp
      have hcomm := (mulMulCLM (B a) (B a)ᵀ).integral_comp_comm hintT
      rw [mulMulCLM_apply] at hcomm
      rw [← hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
      simp [mulMulCLM_apply, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hstep1]
    let g : Ω × (Fin T → Ω) → Matrix n n ℝ := fun p ↦
      (B p.1 * iidProdMatrix B T p.2) * X * (B p.1 * iidProdMatrix B T p.2)ᵀ
    have hg_meas : Measurable g := by
      have hm1 : Measurable (fun p : Ω × (Fin T → Ω) ↦ B p.1 * iidProdMatrix B T p.2) :=
        measurable_matrix_mul (hB_meas.comp measurable_fst)
          ((measurable_iidProdMatrix hB_meas T).comp measurable_snd)
      exact measurable_matrix_mul (measurable_matrix_mul hm1 measurable_const)
        (measurable_matrix_transpose hm1)
    have hg_int : Integrable g (μ.prod (iidMeasure μ T)) := by
      refine integrable_of_measurable_of_norm_le hg_meas (C := ‖X‖) fun p ↦ ?_
      have hBp : ‖B p.1 * iidProdMatrix B T p.2‖ ≤ 1 := by
        calc
          ‖B p.1 * iidProdMatrix B T p.2‖
            ≤ ‖B p.1‖ * ‖iidProdMatrix B T p.2‖ := norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul (hB p.1).norm_le_one (norm_iidProdMatrix_le_one hB T p.2)
            (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      calc
        ‖g p‖ ≤ ‖(B p.1 * iidProdMatrix B T p.2) * X‖ *
            ‖(B p.1 * iidProdMatrix B T p.2)ᵀ‖ := norm_mul_le _ _
        _ ≤ ‖B p.1 * iidProdMatrix B T p.2‖ * ‖X‖ *
            ‖(B p.1 * iidProdMatrix B T p.2)ᵀ‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖B p.1 * iidProdMatrix B T p.2‖ * ‖X‖ *
            ‖B p.1 * iidProdMatrix B T p.2‖ := by rw [norm_transpose_eq]
        _ ≤ 1 * ‖X‖ * 1 := by gcongr
        _ = ‖X‖ := by ring
    rw [← MeasureTheory.integral_prod g hg_int]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ω) (Fin.last T)
    have hmp : MeasurePreserving e (iidMeasure μ (T + 1)) (μ.prod (iidMeasure μ T)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ μ) (Fin.last T)
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω)) * X *
        (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω))ᵀ =
      iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ
    rw [← iidProdMatrix_succ]

variable [MeasurableSpace Ω']

omit [Fintype n] [DecidableEq n] in
/-- Any i.i.d. sequence `B_seq : ℕ → Ω' → Matrix n n ℝ` with marginal law matching `B` under `μ`
has the same finite-dimensional joint distribution on `Fin m → Matrix n n ℝ` as the canonical
product sample `ω ↦ (i ↦ B (ω i))` under `iidMeasure μ m`. -/
theorem identDistrib_pi_of_iid {μ : Measure Ω} [IsProbabilityMeasure μ]
    (μ' : Measure Ω')
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    {B_seq : ℕ → Ω' → Matrix n n ℝ}
    (h_indep : ProbabilityTheory.iIndepFun B_seq μ')
    (h_ident : ∀ k, ProbabilityTheory.IdentDistrib (B_seq k) B μ' μ) (m : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω' (i : Fin m) ↦ B_seq i.val ω')
      (fun ω (i : Fin m) ↦ B (ω i)) μ' (iidMeasure μ m) := by
  have h_ae : ∀ i : Fin m, AEMeasurable (B_seq i.val) μ' :=
    fun i ↦ (h_ident i.val).aemeasurable_fst
  have h_fin_indep : ProbabilityTheory.iIndepFun (fun (i : Fin m) ω' ↦ B_seq i.val ω') μ' :=
    h_indep.precomp Fin.val_injective
  refine
    { aemeasurable_fst := AEMeasurable.of_eval h_ae
      aemeasurable_snd :=
        (Measurable.of_eval fun i ↦ hB_meas.comp (measurable_pi_apply i)).aemeasurable
      map_eq := ?_ }
  rw [h_fin_indep.map_fun_eq_pi_map h_ae, iidMeasure_def,
    Measure.pi_map_pi (fun _ : Fin m ↦ hB_meas.aemeasurable)]
  congr 1
  ext i : 1
  exact (h_ident i.val).map_eq

/-- **Product representation of `Φ^T`** for any i.i.d. sequence `B_seq : ℕ → Ω' → Matrix n n ℝ` on
an arbitrary probability space `(Ω', μ')`. -/
theorem iterate_markovOp_eq_integral_prefixProd_of_iid {μ : Measure Ω} [IsProbabilityMeasure μ]
    (μ' : Measure Ω')
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω))
    {B_seq : ℕ → Ω' → Matrix n n ℝ}
    (h_indep : ProbabilityTheory.iIndepFun B_seq μ')
    (h_ident : ∀ k, ProbabilityTheory.IdentDistrib (B_seq k) B μ' μ)
    (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X =
      ∫ ω', prefixProd (fun k ↦ B_seq k ω') T * X *
        (prefixProd (fun k ↦ B_seq k ω') T)ᵀ ∂μ' := by
  rw [iterate_markovOp_eq_integral_iidProdMatrix hB_meas hB T X]
  let Φ : (Fin T → Matrix n n ℝ) → Matrix n n ℝ := fun M ↦
    iidProdMatrix id T M * X * (iidProdMatrix id T M)ᵀ
  have hΦ_meas : Measurable Φ := by
    have hm : Measurable (iidProdMatrix (id : Matrix n n ℝ → Matrix n n ℝ) T) :=
      measurable_iidProdMatrix measurable_id T
    exact measurable_matrix_mul (measurable_matrix_mul hm measurable_const)
      (measurable_matrix_transpose hm)
  have hid := (identDistrib_pi_of_iid μ' hB_meas h_indep h_ident T).comp hΦ_meas
  have heq :
      (∫ ω', Φ (fun i : Fin T ↦ B_seq i.val ω') ∂μ') =
        ∫ ω, iidProdMatrix B T ω * X * (iidProdMatrix B T ω)ᵀ ∂(iidMeasure μ T) :=
    hid.integral_eq
  rw [← heq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
  dsimp [Φ, iidProdMatrix]
  have hpref : prefixProd (iidSample id T (fun i : Fin T ↦ B_seq i.val ω')) T =
      prefixProd (fun k ↦ B_seq k ω') T := by
    refine prefixProd_congr fun k hk ↦ ?_
    simp [iidSample, hk]
  rw [hpref]

end ProductRepresentation

/-! ### 4. Leave-One-Out Identity for `Φ^T - Φ^{T+1}` -/

section LeaveOneOutIdentity

variable [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- Removing the `t`-th coordinate (`t : Fin (T + 1)`) is measure-preserving from
`iidMeasure μ (T + 1)` to `iidMeasure μ T`. -/
theorem measurePreserving_removeNth (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ)
    (t : Fin (T + 1)) :
    MeasurePreserving (t.removeNth : (Fin (T + 1) → Ω) → (Fin T → Ω))
      (iidMeasure μ (T + 1)) (iidMeasure μ T) :=
  measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ μ) t)

/-- Each leave-one-out product `O_t` (`t : Fin (T + 1)`) satisfies
`𝔼[O_t X O_tᵀ] = Φ^T(X)`. -/
theorem integral_iidLeaveOneOutMatrix_eq_iterate_markovOp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (t : Fin (T + 1))
    (X : Matrix n n ℝ) :
    (∫ ω, iidLeaveOneOutMatrix B T ω t.val * X *
      (iidLeaveOneOutMatrix B T ω t.val)ᵀ ∂(iidMeasure μ (T + 1))) =
      (markovOp μ B)^[T] X := by
  simp_rw [iidLeaveOneOutMatrix_eq_iidProdMatrix_removeNth B T _ t]
  have hm := measurable_iidProdMatrix hB_meas T
  have hf_meas :
      Measurable (fun ω' : Fin T → Ω ↦ iidProdMatrix B T ω' * X * (iidProdMatrix B T ω')ᵀ) :=
    measurable_matrix_mul (measurable_matrix_mul hm measurable_const)
      (measurable_matrix_transpose hm)
  have hmp := measurePreserving_removeNth μ T t
  have hid : ProbabilityTheory.IdentDistrib t.removeNth id
      (iidMeasure μ (T + 1)) (iidMeasure μ T) :=
    { aemeasurable_fst := hmp.measurable.aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := by rw [hmp.map_eq, Measure.map_id] }
  have heq := (hid.comp hf_meas).integral_eq
  dsimp at heq
  rw [heq, iterate_markovOp_eq_integral_iidProdMatrix hB_meas hB T X]

/-- **Leave-one-out identity** on the canonical product probability space:
`(Φ^T - Φ^{T+1})(X) = (1 / (T + 1)) • ∫ ω, ∑ k < T + 1, (O_k X O_kᵀ - W_{T+1} X W_{T+1}ᵀ)`. -/
theorem leaveOneOut_identity {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X =
      (1 / (T + 1 : ℝ)) • ∫ ω, ∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
        ∂(iidMeasure μ (T + 1)) := by
  have hint_term : ∀ k ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
        iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
        (iidMeasure μ (T + 1)) :=
    fun k _ ↦ (integrable_iidLeaveOneOutMatrix_conj hB_meas hB T k X).sub
      (integrable_iidProdMatrix_conj hB_meas hB (T + 1) X)
  rw [integral_finsetSum (Finset.range (T + 1)) hint_term]
  have hsum :
      (∑ k ∈ Finset.range (T + 1),
        ∫ ω, (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
          ∂(iidMeasure μ (T + 1))) =
      ∑ k ∈ Finset.range (T + 1), ((markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_sub (integrable_iidLeaveOneOutMatrix_conj hB_meas hB T k X)
      (integrable_iidProdMatrix_conj hB_meas hB (T + 1) X)]
    have hkt : k < T + 1 := Finset.mem_range.mp hk
    have h1 := integral_iidLeaveOneOutMatrix_eq_iterate_markovOp (μ := μ) hB_meas hB T ⟨k, hkt⟩ X
    have h2 := iterate_markovOp_eq_integral_iidProdMatrix (μ := μ) hB_meas hB (T + 1) X
    dsimp at h1
    rw [h1, h2]
  rw [hsum, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (T + 1 : ℝ) ≠ 0 := by positivity
  have hmul : (1 / (T + 1 : ℝ)) * ((T + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact one_div_mul_cancel hne
  rw [hmul, one_smul]

variable [MeasurableSpace Ω']

/-- **Leave-one-out identity** for any i.i.d. sequence `B_seq : ℕ → Ω' → Matrix n n ℝ` on an
arbitrary probability space `(Ω', μ')`. -/
theorem leaveOneOut_identity_of_iid {μ : Measure Ω} [IsProbabilityMeasure μ]
    (μ' : Measure Ω')
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω))
    {B_seq : ℕ → Ω' → Matrix n n ℝ}
    (h_indep : ProbabilityTheory.iIndepFun B_seq μ')
    (h_ident : ∀ k, ProbabilityTheory.IdentDistrib (B_seq k) B μ' μ)
    (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X =
      (1 / (T + 1 : ℝ)) • ∫ ω', ∑ k ∈ Finset.range (T + 1),
        (leaveOneOutProd (fun j ↦ B_seq j ω') (T + 1) k * X *
          (leaveOneOutProd (fun j ↦ B_seq j ω') (T + 1) k)ᵀ -
          prefixProd (fun j ↦ B_seq j ω') (T + 1) * X *
          (prefixProd (fun j ↦ B_seq j ω') (T + 1))ᵀ) ∂μ' := by
  rw [leaveOneOut_identity hB_meas hB T X]
  congr 1
  let Ψ : (Fin (T + 1) → Matrix n n ℝ) → Matrix n n ℝ := fun M ↦
    ∑ k ∈ Finset.range (T + 1),
      (iidLeaveOneOutMatrix id T M k * X * (iidLeaveOneOutMatrix id T M k)ᵀ -
        iidProdMatrix id (T + 1) M * X * (iidProdMatrix id (T + 1) M)ᵀ)
  have hΨ_meas : Measurable Ψ := by
    refine Finset.measurable_sum (Finset.range (T + 1)) fun k _ ↦ ?_
    have hm1 := measurable_iidLeaveOneOutMatrix (n := n) measurable_id T k
    have hm2 := measurable_iidProdMatrix (n := n) measurable_id (T + 1)
    exact (measurable_matrix_mul (measurable_matrix_mul hm1 measurable_const)
      (measurable_matrix_transpose hm1)).sub
      (measurable_matrix_mul (measurable_matrix_mul hm2 measurable_const)
        (measurable_matrix_transpose hm2))
  have hid := (identDistrib_pi_of_iid μ' hB_meas h_indep h_ident (T + 1)).comp hΨ_meas
  have heq :
      (∫ ω', Ψ (fun i : Fin (T + 1) ↦ B_seq i.val ω') ∂μ') =
        ∫ ω, ∑ k ∈ Finset.range (T + 1),
          (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
            iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
          ∂(iidMeasure μ (T + 1)) :=
    hid.integral_eq
  rw [← heq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
  dsimp [Ψ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < T + 1 := Finset.mem_range.mp hk
  have hloo : iidLeaveOneOutMatrix id T (fun i : Fin (T + 1) ↦ B_seq i.val ω') k =
      leaveOneOutProd (fun j ↦ B_seq j ω') (T + 1) k := by
    rw [iidLeaveOneOutMatrix_def, leaveOneOutProd_def, leaveOneOutProd_def]
    congr 1
    · refine suffixProd_congr fun j _ hj ↦ ?_
      simp [iidSample, hj]
    · refine prefixProd_congr fun j hj ↦ ?_
      have hjT : j < T + 1 := lt_trans hj hkt
      simp [iidSample, hjT]
  have hprod : iidProdMatrix id (T + 1) (fun i : Fin (T + 1) ↦ B_seq i.val ω') =
      prefixProd (fun j ↦ B_seq j ω') (T + 1) := by
    rw [iidProdMatrix_def]
    refine prefixProd_congr fun j hj ↦ ?_
    simp [iidSample, hj]
  rw [hloo, hprod, prefixProd_succ]

end LeaveOneOutIdentity

/-! ### 5. Main Operator Norm Bound (`‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)`) -/

section MainTheorem

variable [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- **Pointwise operator norm bound**: for any measurable random positive contraction `B`, any
`T : ℕ`, and any symmetric matrix `X : Matrix n n ℝ`,
`‖(Φ^T - Φ^{T+1})(X)‖ ≤ (3 / (T + 1)) * ‖X‖`. -/
theorem norm_iterate_markovOp_sub_succ_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖(markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X‖ ≤
      (3 / (T + 1 : ℝ)) * ‖X‖ := by
  rw [leaveOneOut_identity hB_meas hB T X, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T + 1 : ℝ))]
  have hpointwise : ∀ ω : Fin (T + 1) → Ω,
      ‖∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)‖ ≤ 3 * ‖X‖ :=
    fun ω ↦ deterministic_leaveOneOut_bound T
      (fun k _ ↦ isPositiveContraction_iidSample hB (T + 1) ω k) hX
  have hint_norm :
      ∫ ω, ‖∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)‖
        ∂(iidMeasure μ (T + 1)) ≤ 3 * ‖X‖ := by
    calc
      ∫ ω, ‖∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)‖
        ∂(iidMeasure μ (T + 1))
        ≤ ∫ _, (3 * ‖X‖) ∂(iidMeasure μ (T + 1)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const (3 * ‖X‖)) (Filter.Eventually.of_forall hpointwise)
      _ = 3 * ‖X‖ := by simp
  calc
    (1 / (T + 1 : ℝ)) * ‖∫ ω, ∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)
        ∂(iidMeasure μ (T + 1))‖
      ≤ (1 / (T + 1 : ℝ)) * ∫ ω, ‖∑ k ∈ Finset.range (T + 1),
        (iidLeaveOneOutMatrix B T ω k * X * (iidLeaveOneOutMatrix B T ω k)ᵀ -
          iidProdMatrix B (T + 1) ω * X * (iidProdMatrix B (T + 1) ω)ᵀ)‖
        ∂(iidMeasure μ (T + 1)) := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ (1 / (T + 1 : ℝ)) * (3 * ‖X‖) := by gcongr
    _ = (3 / (T + 1 : ℝ)) * ‖X‖ := by ring

/-- **Main operator-to-operator norm bound**: for any measurable random positive contraction `B`
and every `T : ℕ`,
`‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)`. -/
theorem opToOpNorm_iterate_markovOp_sub_succ_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) :
    opToOpNorm (fun X ↦ (markovOp μ B)^[T] X - (markovOp μ B)^[T + 1] X) ≤
      3 / (T + 1 : ℝ) :=
  opToOpNorm_le_of_forall_isSymm (by positivity) fun _ hX ↦
    norm_iterate_markovOp_sub_succ_le hB_meas hB T hX

end MainTheorem

end Papers.arxiv_2606_29593
