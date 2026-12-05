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

public import Papers.arxiv_2606_29593.MeanContractionBound
public import Papers.arxiv_2606_29593.KaczmarzAndSgd

/-!
# Last-Iterate Convergence of Constant-Stepsize SGD for Noiseless Least Squares

This module formalizes Corollary 3.3 (`ai-result.tex`, lines 37–55)
of `arXiv:2606.29593v1` (Dereziński & Dong, 2026): the `O(1 / T)` last-iterate expected risk
convergence rate of constant-stepsize stochastic gradient descent (SGD) for noiseless linear
least-squares regression under the fourth-moment condition
`𝔼[‖X‖^2 X Xᵀ] ≤ R • 𝔼[X Xᵀ]`, without assuming any pointwise contraction bound `‖X‖^2 ≤ R`.

## Main declarations

* `Papers.arxiv_2606_29593.leastSquaresRisk`: Population least-squares objective
  `ℛ(θ) = (1 / 2) 𝔼[(⟨θ, X⟩ - Y)^2]`.
* `Papers.arxiv_2606_29593.sgdStep`, `Papers.arxiv_2606_29593.sgdIterateFrom`, and
  `Papers.arxiv_2606_29593.sgdLastIterate`: Single-step constant-stepsize SGD update
  `θ^{(t+1)} = θ^{(t)} - γ (⟨θ^{(t)}, X_t⟩ - Y_t) X_t` and `T`-step iterates starting from
  `θ₀` or `0`.
* `Papers.arxiv_2606_29593.sgdContractionMatrix`, `Papers.arxiv_2606_29593.sgdStep_sub_sol`,
  `Papers.arxiv_2606_29593.sgdIterateFrom_sub_sol`, and
  `Papers.arxiv_2606_29593.sgdLastIterate_sub_sol`: Symmetric SGD error propagation matrix
  `B = I_d - γ X Xᵀ` and the exact product error representation
  `θ^{(T)} - θ^* = -W_T θ^*`.
* `Papers.arxiv_2606_29593.leastSquaresRisk_eq_quadraticForm`: Quadratic-form representation
  `ℛ(θ) = (1 / 2) (θ - θ^*)ᵀ 𝔼[X Xᵀ] (θ - θ^*)` under the noiseless model `⟨θ^*, X⟩ = Y` a.s.
  and fourth-moment integrability `𝔼[‖X‖^4] < ∞`.
* `Papers.arxiv_2606_29593.integrable_norm_sq_sgdContractionMatrix`,
  `Papers.arxiv_2606_29593.sgd_integral_contraction_sq_le`, and
  `Papers.arxiv_2606_29593.sgd_markovOp_one_le_of_fourth_moment`: Mean-contraction inequality
  `𝔼[B^2] ≤ 𝔼[B]` and one-step Loewner drift bound `𝔼[X Xᵀ] ≤ R • (I_d - Φ(I_d))` at stepsize
  `γ = 1 / R` for `0 < R`.
* `Papers.arxiv_2606_29593.noiseless_sgd_expected_risk_le_sharp` and
  `Papers.arxiv_2606_29593.noiseless_sgd_expected_risk_le`: Sharp `R ‖θ^*‖^2 / (T + 1)` and
  Corollary 3.3 `3 R ‖θ^*‖^2 / (T + 1)` last-iterate expected risk bounds for all `0 ≤ R`.
* `Papers.arxiv_2606_29593.twoPointCovariate`, `Papers.arxiv_2606_29593.twoPointResponse`,
  `Papers.arxiv_2606_29593.twoPointCovariate_fourth_moment_le`,
  `Papers.arxiv_2606_29593.not_isPositiveContraction_twoPointCovariate`,
  `Papers.arxiv_2606_29593.twoPointCovariate_noiseless_sgd_risk_le`, and
  `Papers.arxiv_2606_29593.exampleMatrix2x2_sgd_risk_le`: Intended-domain non-vacuity witnesses,
  including a two-point covariate law where `B = I_d - (1 / R) X Xᵀ` is not a pointwise positive
  contraction.
-/

public section

open Filter Function MeasureTheory Metric Matrix ProbabilityTheory Set Topology WithLp
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29593

variable {d Ω : Type*}

/-! ### 1. Population Least-Squares Risk and Constant-Stepsize SGD Recursion -/

/-- Population least-squares risk `ℛ(θ) = (1 / 2) 𝔼[(⟨θ, X⟩ - Y)^2]` for covariates
`X : Ω → d → ℝ` and scalar responses `Y : Ω → ℝ` under measure `μ`. -/
@[expose] noncomputable def leastSquaresRisk [Fintype d] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → d → ℝ) (Y : Ω → ℝ) (θ : d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, (θ ⬝ᵥ X ω - Y ω) ^ 2 ∂μ

theorem leastSquaresRisk_def [Fintype d] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → d → ℝ) (Y : Ω → ℝ) (θ : d → ℝ) :
    leastSquaresRisk μ X Y θ = (1 / 2 : ℝ) * ∫ ω, (θ ⬝ᵥ X ω - Y ω) ^ 2 ∂μ := rfl

/-- Single constant-stepsize SGD update `θ ↦ θ - γ (⟨θ, x⟩ - y) x` for a single sample `(x, y)`. -/
@[expose] def sgdStep [Fintype d] (γ : ℝ) (x : d → ℝ) (y : ℝ) (θ : d → ℝ) : d → ℝ :=
  θ - γ • ((θ ⬝ᵥ x - y) • x)

theorem sgdStep_def [Fintype d] (γ : ℝ) (x : d → ℝ) (y : ℝ) (θ : d → ℝ) :
    sgdStep γ x y θ = θ - γ • ((θ ⬝ᵥ x - y) • x) := rfl

/-- The `T`-step constant-stepsize SGD iterate starting from initial parameter `θ₀ : d → ℝ`
along an i.i.d. observation sequence `ω : Fin T → Ω`. -/
@[expose] def sgdIterateFrom [Fintype d] (X : Ω → d → ℝ) (Y : Ω → ℝ) (γ : ℝ) (θ₀ : d → ℝ) :
    (T : ℕ) → (Fin T → Ω) → (d → ℝ)
  | 0, _ => θ₀
  | T + 1, ω =>
      sgdStep γ (X (ω (Fin.last T))) (Y (ω (Fin.last T)))
        (sgdIterateFrom X Y γ θ₀ T (Fin.init ω))

@[simp]
theorem sgdIterateFrom_zero [Fintype d] (X : Ω → d → ℝ) (Y : Ω → ℝ) (γ : ℝ) (θ₀ : d → ℝ)
    (ω : Fin 0 → Ω) : sgdIterateFrom X Y γ θ₀ 0 ω = θ₀ := rfl

@[simp]
theorem sgdIterateFrom_succ [Fintype d] (X : Ω → d → ℝ) (Y : Ω → ℝ) (γ : ℝ) (θ₀ : d → ℝ)
    (T : ℕ) (ω : Fin (T + 1) → Ω) :
    sgdIterateFrom X Y γ θ₀ (T + 1) ω =
      sgdStep γ (X (ω (Fin.last T))) (Y (ω (Fin.last T)))
        (sgdIterateFrom X Y γ θ₀ T (Fin.init ω)) := rfl

/-- The `T`-step constant-stepsize SGD last iterate starting from `θ^{(0)} = 0`. -/
@[expose] def sgdLastIterate [Fintype d] (X : Ω → d → ℝ) (Y : Ω → ℝ) (γ : ℝ)
    (T : ℕ) (ω : Fin T → Ω) : d → ℝ :=
  sgdIterateFrom X Y γ 0 T ω

theorem sgdLastIterate_def [Fintype d] (X : Ω → d → ℝ) (Y : Ω → ℝ) (γ : ℝ)
    (T : ℕ) (ω : Fin T → Ω) :
    sgdLastIterate X Y γ T ω = sgdIterateFrom X Y γ 0 T ω := rfl

/-! ### 2. SGD Error Contraction Matrix and Product Error Recursion -/

/-- Symmetric SGD error propagation matrix `B = I_d - γ x xᵀ` for stepsize `γ` and covariate `x`. -/
@[expose] def sgdContractionMatrix [DecidableEq d] (γ : ℝ) (x : d → ℝ) :
    Matrix d d ℝ :=
  1 - γ • vecOuter x

theorem sgdContractionMatrix_def [DecidableEq d] (γ : ℝ) (x : d → ℝ) :
    sgdContractionMatrix γ x = 1 - γ • vecOuter x := rfl

/-- Every SGD error propagation matrix `sgdContractionMatrix γ x` is symmetric. -/
theorem sgdContractionMatrix_isSymm [DecidableEq d] (γ : ℝ) (x : d → ℝ) :
    (sgdContractionMatrix γ x).IsSymm :=
  isSymm_one.sub ((vecOuter_isSymm x).smul γ)

private theorem removeNth_last {α : Type*} (T : ℕ) (ω : Fin (T + 1) → α) :
    (Fin.last T).removeNth ω = Fin.init ω := by
  ext j; simp [Fin.removeNth, Fin.init]

/-- Single-step noiseless SGD error recursion: if `x ⬝ᵥ θStar = y`, then
`sgdStep γ x y θ - θStar = sgdContractionMatrix γ x *ᵥ (θ - θStar)`. -/
theorem sgdStep_sub_sol [Fintype d] [DecidableEq d] {γ : ℝ} {x : d → ℝ} {y : ℝ}
    {θStar : d → ℝ} (hxy : x ⬝ᵥ θStar = y) (θ : d → ℝ) :
    sgdStep γ x y θ - θStar = sgdContractionMatrix γ x *ᵥ (θ - θStar) := by
  rw [sgdStep_def, sgdContractionMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
    vecOuter_mulVec, dotProduct_comm θ x, ← hxy, ← dotProduct_sub, dotProduct_comm x (θ - θStar)]
  abel

/-- `T`-step noiseless SGD error product formula from initial parameter `θ₀`: if
`X (ω t) ⬝ᵥ θStar = Y (ω t)` for every `t : Fin T`, then
`sgdIterateFrom X Y γ θ₀ T ω - θStar =
  iidProdMatrix (fun a ↦ sgdContractionMatrix γ (X a)) T ω *ᵥ (θ₀ - θStar)`. -/
theorem sgdIterateFrom_sub_sol [Fintype d] [DecidableEq d]
    {X : Ω → d → ℝ} {Y : Ω → ℝ} {θStar : d → ℝ} {T : ℕ} {ω : Fin T → Ω}
    (hXY : ∀ t : Fin T, X (ω t) ⬝ᵥ θStar = Y (ω t)) (γ : ℝ) (θ₀ : d → ℝ) :
    sgdIterateFrom X Y γ θ₀ T ω - θStar =
      iidProdMatrix (fun a ↦ sgdContractionMatrix γ (X a)) T ω *ᵥ (θ₀ - θStar) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sgdIterateFrom_succ, sgdStep_sub_sol (hXY (Fin.last T)),
      ih (ω := Fin.init ω) (fun t ↦ hXY t.castSucc),
      mulVec_mulVec, iidProdMatrix_succ, removeNth_last]

/-- `T`-step noiseless SGD last-iterate error product formula (starting from `θ^{(0)} = 0`): if
`X (ω t) ⬝ᵥ θStar = Y (ω t)` for every `t : Fin T`, then
`sgdLastIterate X Y γ T ω - θStar =
  -(iidProdMatrix (fun a ↦ sgdContractionMatrix γ (X a)) T ω *ᵥ θStar)`. -/
theorem sgdLastIterate_sub_sol [Fintype d] [DecidableEq d]
    {X : Ω → d → ℝ} {Y : Ω → ℝ} {θStar : d → ℝ} {T : ℕ} {ω : Fin T → Ω}
    (hXY : ∀ t : Fin T, X (ω t) ⬝ᵥ θStar = Y (ω t)) (γ : ℝ) :
    sgdLastIterate X Y γ T ω - θStar =
      -(iidProdMatrix (fun a ↦ sgdContractionMatrix γ (X a)) T ω *ᵥ θStar) := by
  rw [sgdLastIterate_def, sgdIterateFrom_sub_sol hXY, zero_sub, mulVec_neg]

/-! ### 3. Integrability and Quadratic-Form Representation of the Population Risk -/

private noncomputable def sgdQuadFormCLM [Fintype d] (v : d → ℝ) : Matrix d d ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }

private noncomputable def matrixTraceCLM [Fintype d] : Matrix d d ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ∑ i : d, M i i
      map_add' := fun M N ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by simp [Finset.mul_sum] }

private theorem measurable_vecOuter [MeasurableSpace Ω] {X : Ω → d → ℝ} (hX_meas : Measurable X) :
    Measurable (fun ω ↦ vecOuter (X ω)) := by
  rw [Matrix.measurable_iff]; intro i j; simp only [vecOuter_apply]
  exact (measurable_pi_apply i |>.comp hX_meas).mul (measurable_pi_apply j |>.comp hX_meas)

private theorem measurable_sgdContractionMatrix [DecidableEq d] [MeasurableSpace Ω]
    {X : Ω → d → ℝ} (hX_meas : Measurable X) (γ : ℝ) :
    Measurable (fun ω ↦ sgdContractionMatrix γ (X ω)) := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [sgdContractionMatrix_def, Matrix.sub_apply, Matrix.smul_apply, vecOuter_apply,
    smul_eq_mul]
  exact measurable_const.sub
    (measurable_const.mul ((measurable_pi_apply i |>.comp hX_meas).mul
      (measurable_pi_apply j |>.comp hX_meas)))

private theorem integrable_vecOuter_of_int4 [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ) :
    Integrable (fun ω ↦ vecOuter (X ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hX_int4).mono'
    (measurable_vecOuter hX_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, norm_vecOuter_eq_norm_sq]
  have hsq : 0 ≤ (‖toLp 2 (X ω)‖ ^ 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

private theorem integrable_norm_sq_smul_vecOuter [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ) :
    Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω)) μ := by
  have hdot_meas : Measurable (fun ω ↦ X ω ⬝ᵥ X ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i |>.comp hX_meas).mul (measurable_pi_apply i |>.comp hX_meas)
  have hnorm_meas : Measurable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 2) := by
    simpa only [dotProduct_self_eq_norm_toLp_sq] using hdot_meas
  refine hX_int4.mono' (hnorm_meas.smul (measurable_vecOuter hX_meas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_vecOuter_eq_norm_sq]
  ring_nf; exact le_rfl

/-- Quadratic-form identity for the population least-squares risk in the noiseless model
`⟨θ^*, X⟩ = Y` almost surely:
`leastSquaresRisk μ X Y θ =
  (1 / 2) * ((θ - θStar) ⬝ᵥ ((∫ ω, vecOuter (X ω) ∂μ) *ᵥ (θ - θStar)))`. -/
theorem leastSquaresRisk_eq_quadraticForm [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {Y : Ω → ℝ} {θStar : d → ℝ} (hXY : ∀ᵐ ω ∂μ, X ω ⬝ᵥ θStar = Y ω) (θ : d → ℝ) :
    leastSquaresRisk μ X Y θ =
      (1 / 2 : ℝ) * ((θ - θStar) ⬝ᵥ ((∫ ω, vecOuter (X ω) ∂μ) *ᵥ (θ - θStar))) := by
  have hint_outer := integrable_vecOuter_of_int4 hX_meas hX_int4
  rw [leastSquaresRisk_def]
  congr 1
  have hae : (fun ω ↦ (θ ⬝ᵥ X ω - Y ω) ^ 2) =ᵐ[μ]
      fun ω ↦ sgdQuadFormCLM (θ - θStar) (vecOuter (X ω)) := by
    refine hXY.mono fun ω hω ↦ ?_
    change (θ ⬝ᵥ X ω - Y ω) ^ 2 = (θ - θStar) ⬝ᵥ (vecOuter (X ω) *ᵥ (θ - θStar))
    rw [dotProduct_vecOuter_mulVec, ← hω, dotProduct_comm θ (X ω), ← dotProduct_sub]
  rw [integral_congr_ae hae, (sgdQuadFormCLM (θ - θStar)).integral_comp_comm hint_outer]; rfl

/-! ### 4. Fourth-Moment Mean-Contraction and One-Step Loewner Drift Lemmas -/

/-- Under fourth-moment integrability `𝔼[‖X‖^4] < ∞`, the SGD error propagation matrix
`B = sgdContractionMatrix γ (X ω)` satisfies `𝔼[‖B‖^2] < ∞`. -/
theorem integrable_norm_sq_sgdContractionMatrix [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ) (γ : ℝ) :
    Integrable (fun ω ↦ ‖sgdContractionMatrix γ (X ω)‖ ^ 2) μ := by
  have h1 : ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
    obtain (_ | _) := subsingleton_or_nontrivial (Matrix d d ℝ)
    · simp [Subsingleton.elim (1 : Matrix d d ℝ) 0]
    · exact le_of_eq CStarRing.norm_one
  refine ((integrable_const (2 : ℝ)).add (hX_int4.const_mul (2 * γ ^ 2))).mono'
    ((measurable_sgdContractionMatrix hX_meas γ).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have hB_le : ‖sgdContractionMatrix γ (X ω)‖ ≤ 1 + |γ| * ‖toLp 2 (X ω)‖ ^ 2 := by
    rw [sgdContractionMatrix_def]
    calc
      ‖(1 : Matrix d d ℝ) - γ • vecOuter (X ω)‖
        ≤ ‖(1 : Matrix d d ℝ)‖ + ‖γ • vecOuter (X ω)‖ := norm_sub_le _ _
      _ ≤ 1 + |γ| * ‖toLp 2 (X ω)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_vecOuter_eq_norm_sq]; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hB_le 2
  have habs : |γ| ^ 2 = γ ^ 2 := sq_abs γ
  have hpow4 : (‖toLp 2 (X ω)‖ ^ 2) ^ 2 = ‖toLp 2 (X ω)‖ ^ 4 := by ring
  nlinarith [sq_nonneg (1 - |γ| * ‖toLp 2 (X ω)‖ ^ 2)]

private theorem sgdContractionMatrix_mul_self [Fintype d] [DecidableEq d] (R : ℝ) (x : d → ℝ) :
    sgdContractionMatrix (1 / R) x * sgdContractionMatrix (1 / R) x =
      sgdContractionMatrix (1 / R) x - (1 / R) • vecOuter x +
        (1 / R ^ 2) • (‖toLp 2 x‖ ^ 2 • vecOuter x) := by
  rw [sgdContractionMatrix_def, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, vecOuter_mul_self,
    dotProduct_self_eq_norm_toLp_sq, smul_smul]
  have hcoef : (1 / R) * (1 / R) = 1 / R ^ 2 := by ring
  rw [hcoef, smul_smul]
  abel_nf

/-- **Fourth-moment mean-contraction inequality**: for `0 < R` and stepsize `γ = 1 / R`, the
fourth-moment condition `𝔼[‖X‖^2 X Xᵀ] ≤ R • 𝔼[X Xᵀ]` implies `𝔼[B^2] ≤ 𝔼[B]` in the Loewner
order for `B = I_d - (1 / R) X Xᵀ`. -/
theorem sgd_integral_contraction_sq_le [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {R : ℝ} (hR : 0 < R)
    (h_fourth : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ ≤ R • ∫ ω, vecOuter (X ω) ∂μ) :
    ∫ ω, sgdContractionMatrix (1 / R) (X ω) * sgdContractionMatrix (1 / R) (X ω) ∂μ ≤
      ∫ ω, sgdContractionMatrix (1 / R) (X ω) ∂μ := by
  let B : Ω → Matrix d d ℝ := fun ω ↦ sgdContractionMatrix (1 / R) (X ω)
  have hint_outer := integrable_vecOuter_of_int4 hX_meas hX_int4
  have hint_fourth := integrable_norm_sq_smul_vecOuter hX_meas hX_int4
  have hint_B : Integrable B μ :=
    (integrable_const (1 : Matrix d d ℝ)).sub (hint_outer.smul (1 / R))
  have hint_sub : Integrable (fun ω ↦ B ω - (1 / R) • vecOuter (X ω)) μ :=
    hint_B.sub (hint_outer.smul (1 / R))
  have hint_rem : Integrable (fun ω ↦ (1 / R ^ 2) • (‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω))) μ :=
    hint_fourth.smul (1 / R ^ 2)
  have hid : (fun ω ↦ B ω * B ω) = fun ω ↦
      (B ω - (1 / R) • vecOuter (X ω)) +
        (1 / R ^ 2) • (‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω)) :=
    funext fun ω ↦ sgdContractionMatrix_mul_self R (X ω)
  have hsub := integral_sub hint_B (hint_outer.smul (1 / R))
  dsimp only [Pi.sub_apply, Pi.smul_apply] at hsub
  rw [show (∫ ω, sgdContractionMatrix (1 / R) (X ω) * sgdContractionMatrix (1 / R) (X ω) ∂μ) =
      ∫ ω, B ω * B ω ∂μ from rfl, hid,
    integral_add hint_sub hint_rem, hsub,
    integral_smul (1 / R) (fun ω ↦ vecOuter (X ω)),
    integral_smul (1 / R ^ 2) (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω))]
  have hterm_le : (1 / R ^ 2) • (∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ) ≤
      (1 / R) • ∫ ω, vecOuter (X ω) ∂μ := by
    refine (smul_le_smul_of_nonneg_left h_fourth (by positivity)).trans_eq ?_
    rw [smul_smul]; congr 1; field_simp [hR.ne']
  rw [← sub_nonneg]
  have halg : (∫ ω, B ω ∂μ) -
      ((∫ ω, B ω ∂μ - (1 / R) • ∫ ω, vecOuter (X ω) ∂μ) +
        (1 / R ^ 2) • ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ) =
      (1 / R) • ∫ ω, vecOuter (X ω) ∂μ -
        (1 / R ^ 2) • ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ := by
    ext i j; simp; ring
  exact halg ▸ sub_nonneg.mpr hterm_le

/-- **One-step Loewner drift bound for SGD**: for `0 < R` and stepsize `γ = 1 / R`, the
fourth-moment condition implies `𝔼[X Xᵀ] ≤ R • (I_d - Φ(I_d))` where
`Φ(M) = 𝔼[B M B]` is the Markov operator of `B = I_d - (1 / R) X Xᵀ`. -/
theorem sgd_markovOp_one_le_of_fourth_moment [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {R : ℝ} (hR : 0 < R)
    (h_fourth : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ ≤ R • ∫ ω, vecOuter (X ω) ∂μ) :
    ∫ ω, vecOuter (X ω) ∂μ ≤
      R • (1 - markovOp μ (fun ω ↦ sgdContractionMatrix (1 / R) (X ω)) 1) := by
  have hint_outer := integrable_vecOuter_of_int4 hX_meas hX_int4
  have hmean := sgd_integral_contraction_sq_le hX_meas hX_int4 hR h_fourth
  have hphi1 : markovOp μ (fun ω ↦ sgdContractionMatrix (1 / R) (X ω)) 1 =
      ∫ ω, sgdContractionMatrix (1 / R) (X ω) * sgdContractionMatrix (1 / R) (X ω) ∂μ := by
    simp [markovOp_def]
  have hB_int : ∫ ω, sgdContractionMatrix (1 / R) (X ω) ∂μ =
      (1 : Matrix d d ℝ) - (1 / R) • ∫ ω, vecOuter (X ω) ∂μ := by
    have hsub := integral_sub (integrable_const (1 : Matrix d d ℝ)) (hint_outer.smul (1 / R))
    dsimp only [Pi.sub_apply, Pi.smul_apply] at hsub
    rw [show (fun ω ↦ sgdContractionMatrix (1 / R) (X ω)) =
        fun ω ↦ (1 : Matrix d d ℝ) - (1 / R) • vecOuter (X ω) from rfl,
      hsub, integral_const, probReal_univ, one_smul, integral_smul]
  have hmean' : markovOp μ (fun ω ↦ sgdContractionMatrix (1 / R) (X ω)) 1 ≤
      (1 : Matrix d d ℝ) - (1 / R) • ∫ ω, vecOuter (X ω) ∂μ := by
    rw [hphi1]; exact hmean.trans_eq hB_int
  have h1 : (1 / R) • ∫ ω, vecOuter (X ω) ∂μ ≤
      1 - markovOp μ (fun ω ↦ sgdContractionMatrix (1 / R) (X ω)) 1 := by
    rw [← sub_nonneg] at hmean' ⊢; convert hmean' using 1; abel
  rw [← sub_nonneg]
  have h2 := smul_nonneg hR.le (sub_nonneg.mpr h1)
  rw [smul_sub, smul_smul, mul_one_div_cancel hR.ne', one_smul] at h2; exact h2

/-! ### 5. Corollary 3.3: Last-Iterate Expected Risk Convergence for Noiseless SGD -/

private theorem noiseless_sgd_expected_risk_zero [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω}
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {Y : Ω → ℝ} {θStar : d → ℝ} (hXY : ∀ᵐ ω ∂μ, X ω ⬝ᵥ θStar = Y ω)
    (h_fourth : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ ≤ (0 : ℝ) • ∫ ω, vecOuter (X ω) ∂μ)
    (T : ℕ) :
    ∫ ω, leastSquaresRisk μ X Y (sgdLastIterate X Y (1 / (0 : ℝ)) T ω) ∂(iidMeasure μ T) ≤
      (0 * ‖toLp 2 θStar‖ ^ 2) / (T + 1 : ℝ) := by
  have hint_fourth := integrable_norm_sq_smul_vecOuter hX_meas hX_int4
  have hnonneg : 0 ≤ ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ :=
    integral_nonneg_of_forall μ fun ω ↦ smul_nonneg (sq_nonneg _) (vecOuter_posSemidef (X ω))
  have hzero_mat : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ = 0 :=
    le_antisymm (h_fourth.trans_eq (zero_smul _ _)) hnonneg
  have htrace_eq : (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) =
      fun ω ↦ matrixTraceCLM (‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω)) := by
    funext ω
    change ‖toLp 2 (X ω)‖ ^ 4 = ∑ i : d, ‖toLp 2 (X ω)‖ ^ 2 * (X ω i * X ω i)
    rw [← Finset.mul_sum, show (∑ i : d, X ω i * X ω i) = X ω ⬝ᵥ X ω from rfl,
      dotProduct_self_eq_norm_toLp_sq]; ring
  have hint_norm4_zero : ∫ ω, ‖toLp 2 (X ω)‖ ^ 4 ∂μ = 0 := by
    rw [htrace_eq, matrixTraceCLM.integral_comp_comm hint_fourth, hzero_mat, map_zero]
  have hnorm4_ae : (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity) hX_int4).mp hint_norm4_zero
  have hrisk_zero : ∀ θ : d → ℝ, leastSquaresRisk μ X Y θ = 0 := by
    intro θ
    rw [leastSquaresRisk_def]
    have hae : (fun ω ↦ (θ ⬝ᵥ X ω - Y ω) ^ 2) =ᵐ[μ] 0 := by
      refine (hnorm4_ae.and hXY).mono fun ω ⟨h4, hxy⟩ ↦ ?_
      have hX0 : X ω = 0 := by
        have hn : ‖toLp 2 (X ω)‖ = 0 := (pow_eq_zero_iff (by decide)).mp h4
        exact congr_arg ofLp (norm_eq_zero.mp hn)
      simp [hX0, ← hxy]
    simp [integral_congr_ae hae]
  simp [hrisk_zero]

/-- **Sharp last-iterate expected risk bound for noiseless SGD**: for any `0 ≤ R`, any
measurably distributed `(X, Y)` with `𝔼[‖X‖^4] < ∞`, `⟨θ^*, X⟩ = Y` almost surely, and
`𝔼[‖X‖^2 X Xᵀ] ≤ R • 𝔼[X Xᵀ]`, constant-stepsize SGD with `γ = 1 / R` satisfies
`𝔼[ℛ(θ^{(T)})] ≤ (R * ‖θ^*‖^2) / (T + 1)`. -/
theorem noiseless_sgd_expected_risk_le_sharp [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {Y : Ω → ℝ} {θStar : d → ℝ} (hXY : ∀ᵐ ω ∂μ, X ω ⬝ᵥ θStar = Y ω)
    {R : ℝ} (hR : 0 ≤ R)
    (h_fourth : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ ≤ R • ∫ ω, vecOuter (X ω) ∂μ)
    (T : ℕ) :
    ∫ ω, leastSquaresRisk μ X Y (sgdLastIterate X Y (1 / R) T ω) ∂(iidMeasure μ T) ≤
      (R * ‖toLp 2 θStar‖ ^ 2) / (T + 1 : ℝ) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · exact noiseless_sgd_expected_risk_zero hX_meas hX_int4 hXY h_fourth T
  · let B : Ω → Matrix d d ℝ := fun a ↦ sgdContractionMatrix (1 / R) (X a)
    let covX : Matrix d d ℝ := ∫ a, vecOuter (X a) ∂μ
    have hB_meas : Measurable B := measurable_sgdContractionMatrix hX_meas (1 / R)
    have hB_symm : ∀ a, (B a).IsSymm := fun a ↦ sgdContractionMatrix_isSymm (1 / R) (X a)
    have hB_int2 : Integrable (fun a ↦ ‖B a‖ ^ 2) μ :=
      integrable_norm_sq_sgdContractionMatrix hX_meas hX_int4 (1 / R)
    have hB_mean : ∫ a, B a * B a ∂μ ≤ ∫ a, B a ∂μ :=
      sgd_integral_contraction_sq_le hX_meas hX_int4 hR_pos h_fourth
    have hae_coord : ∀ᵐ ω ∂(iidMeasure μ T), ∀ t : Fin T, X (ω t) ⬝ᵥ θStar = Y (ω t) :=
      ae_all_iff.mpr fun t ↦
        (measurePreserving_eval (fun _ : Fin T ↦ μ) t).quasiMeasurePreserving.ae hXY
    have hae_risk :
        (fun ω : Fin T → Ω ↦ leastSquaresRisk μ X Y (sgdLastIterate X Y (1 / R) T ω)) =ᵐ[
          iidMeasure μ T]
        fun ω ↦ (1 / 2 : ℝ) *
          ((iidProdMatrix B T ω *ᵥ θStar) ⬝ᵥ (covX *ᵥ (iidProdMatrix B T ω *ᵥ θStar))) := by
      refine hae_coord.mono fun ω hω ↦ ?_
      dsimp only
      rw [leastSquaresRisk_eq_quadraticForm hX_meas hX_int4 hXY, sgdLastIterate_sub_sol hω (1 / R),
        mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [integral_congr_ae hae_risk, integral_const_mul,
      integral_dotProduct_iidProdMatrix_mulVec_of_int2 hB_meas hB_symm hB_int2 T covX θStar]
    have hcovX_pos : 0 ≤ covX := integral_nonneg_of_forall μ fun a ↦ vecOuter_posSemidef (X a)
    have hcovX_le : covX ≤ R • (1 - markovOp μ B 1) :=
      sgd_markovOp_one_le_of_fourth_moment hX_meas hX_int4 hR_pos h_fourth
    have hnorm : ‖(markovOp μ B)^[T] covX‖ ≤ (2 / (T + 1 : ℝ)) * R :=
      norm_iterate_markovOp_le_of_le_smul_one_sub_of_mean hB_meas hB_symm hB_int2 hB_mean
        hcovX_pos hR_pos.le hcovX_le T
    have hquad : θStar ⬝ᵥ (((markovOp μ B)^[T] covX) *ᵥ θStar) ≤
        ‖(markovOp μ B)^[T] covX‖ * ‖toLp 2 θStar‖ ^ 2 :=
      dotProduct_mulVec_le_norm_mul_norm_sq _ θStar
    calc
      (1 / 2 : ℝ) * (θStar ⬝ᵥ (((markovOp μ B)^[T] covX) *ᵥ θStar))
        ≤ (1 / 2 : ℝ) * (‖(markovOp μ B)^[T] covX‖ * ‖toLp 2 θStar‖ ^ 2) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (((2 / (T + 1 : ℝ)) * R) * ‖toLp 2 θStar‖ ^ 2) := by gcongr
      _ = (R * ‖toLp 2 θStar‖ ^ 2) / (T + 1 : ℝ) := by ring

/-- **Corollary 3.3 (Last-iterate convergence of constant-stepsize SGD for noiseless least
squares)**: in the noiseless regression model `⟨θ^*, X⟩ = Y` almost surely with fourth-moment
condition `𝔼[‖X‖^2 X Xᵀ] ≤ R • 𝔼[X Xᵀ]` (`0 ≤ R`) and `𝔼[‖X‖^4] < ∞`, constant-stepsize SGD with
`γ = 1 / R` satisfies
`𝔼[ℛ(θ^{(T)})] ≤ (3 * R * ‖θ^*‖^2) / (T + 1)`. -/
theorem noiseless_sgd_expected_risk_le [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → d → ℝ} (hX_meas : Measurable X)
    (hX_int4 : Integrable (fun ω ↦ ‖toLp 2 (X ω)‖ ^ 4) μ)
    {Y : Ω → ℝ} {θStar : d → ℝ} (hXY : ∀ᵐ ω ∂μ, X ω ⬝ᵥ θStar = Y ω)
    {R : ℝ} (hR : 0 ≤ R)
    (h_fourth : ∫ ω, ‖toLp 2 (X ω)‖ ^ 2 • vecOuter (X ω) ∂μ ≤ R • ∫ ω, vecOuter (X ω) ∂μ)
    (T : ℕ) :
    ∫ ω, leastSquaresRisk μ X Y (sgdLastIterate X Y (1 / R) T ω) ∂(iidMeasure μ T) ≤
      (3 * R * ‖toLp 2 θStar‖ ^ 2) / (T + 1 : ℝ) := by
  have hT1 : 0 < (T + 1 : ℝ) := by positivity
  have hnum : R * ‖toLp 2 θStar‖ ^ 2 ≤ 3 * R * ‖toLp 2 θStar‖ ^ 2 := by
    have hprod : 0 ≤ R * ‖toLp 2 θStar‖ ^ 2 := mul_nonneg hR (sq_nonneg _)
    linarith
  exact (noiseless_sgd_expected_risk_le_sharp hX_meas hX_int4 hXY hR h_fourth T).trans
    (div_le_div_of_nonneg_right hnum hT1.le)

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

/-- Two-point 1-dimensional covariate law `X ∈ {![1], ![2]}` under `uniformRowMeasure (Fin 2)`. -/
def twoPointCovariate : Fin 2 → Fin 1 → ℝ := ![![1], ![2]]

/-- Noiseless response `Y_i = ⟨θ^*, X_i⟩` for `twoPointCovariate`. -/
def twoPointResponse (θStar : Fin 1 → ℝ) (i : Fin 2) : ℝ := twoPointCovariate i ⬝ᵥ θStar

/-- `twoPointCovariate` satisfies the fourth-moment condition
`𝔼[‖X‖^2 X Xᵀ] ≤ (17 / 5) • 𝔼[X Xᵀ]` under `uniformRowMeasure (Fin 2)`. -/
theorem twoPointCovariate_fourth_moment_le :
    ∫ i, ‖toLp 2 (twoPointCovariate i)‖ ^ 2 • vecOuter (twoPointCovariate i)
        ∂(uniformRowMeasure (Fin 2)) ≤
      (17 / 5 : ℝ) • ∫ i, vecOuter (twoPointCovariate i) ∂(uniformRowMeasure (Fin 2)) := by
  rw [integral_uniformRowMeasure, integral_uniformRowMeasure]
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, ← dotProduct_self_eq_norm_toLp_sq]
  refine le_of_eq ?_
  ext a b
  fin_cases a; fin_cases b
  simp [twoPointCovariate, vecOuter_apply, dotProduct]
  norm_num

/-- At `R = 17 / 5`, the SGD propagation matrix `I_1 - (1 / R) X_1 X_1ᵀ = [[-3 / 17]]` for the
second atom `X_1 = ![2]` is **not** a positive contraction, showing that Corollary 3.3 applies
genuinely beyond pointwise positive contractions. -/
theorem not_isPositiveContraction_twoPointCovariate :
    ¬ IsPositiveContraction
      (sgdContractionMatrix (1 / (17 / 5 : ℝ)) (twoPointCovariate 1)) := by
  intro hpc
  have hpos := hpc.nonneg
  rw [nonneg_iff_posSemidef] at hpos
  have hquad := hpos.dotProduct_mulVec_nonneg ![1]
  simp [sgdContractionMatrix_def, twoPointCovariate, vecOuter_apply, dotProduct, mulVec] at hquad
  norm_num at hquad

/-- Concrete instantiation of `noiseless_sgd_expected_risk_le` on the two-point covariate
distribution `twoPointCovariate` with `R = 17 / 5`. -/
theorem twoPointCovariate_noiseless_sgd_risk_le (θStar : Fin 1 → ℝ) (T : ℕ) :
    ∫ ω, leastSquaresRisk (uniformRowMeasure (Fin 2)) twoPointCovariate
        (twoPointResponse θStar)
        (sgdLastIterate twoPointCovariate (twoPointResponse θStar) (1 / (17 / 5 : ℝ)) T ω)
        ∂(iidMeasure (uniformRowMeasure (Fin 2)) T) ≤
      (3 * (17 / 5 : ℝ) * ‖toLp 2 θStar‖ ^ 2) / (T + 1 : ℝ) := by
  have := isProbabilityMeasure_uniformRowMeasure (m := Fin 2)
  exact noiseless_sgd_expected_risk_le Measurable.of_discrete
    (Integrable.of_finite) (Filter.Eventually.of_forall fun _ ↦ rfl) (by norm_num)
    twoPointCovariate_fourth_moment_le T

/-- Concrete `2 × 2` instantiation of `noiseless_sgd_expected_risk_le` on the rows of
`exampleMatrix2x2 = [[2, 1], [1, 2]]` under `uniformRowMeasure (Fin 2)` with `R = 5`. -/
theorem exampleMatrix2x2_sgd_risk_le (T : ℕ) :
    ∫ ω, leastSquaresRisk (uniformRowMeasure (Fin 2)) (fun i ↦ exampleMatrix2x2 i)
        exampleTarget2
        (sgdLastIterate (fun i ↦ exampleMatrix2x2 i) exampleTarget2 (1 / (5 : ℝ)) T ω)
        ∂(iidMeasure (uniformRowMeasure (Fin 2)) T) ≤
      (3 * (5 : ℝ) * ‖toLp 2 exampleSol2‖ ^ 2) / (T + 1 : ℝ) := by
  have := isProbabilityMeasure_uniformRowMeasure (m := Fin 2)
  have hXY : ∀ᵐ i ∂(uniformRowMeasure (Fin 2)), exampleMatrix2x2 i ⬝ᵥ exampleSol2 =
      exampleTarget2 i :=
    Filter.Eventually.of_forall fun i ↦ congr_fun exampleMatrix2x2_mulVec_sol i
  have h_fourth :
      ∫ i, ‖toLp 2 (exampleMatrix2x2 i)‖ ^ 2 • vecOuter (exampleMatrix2x2 i)
          ∂(uniformRowMeasure (Fin 2)) ≤
        (5 : ℝ) • ∫ i, vecOuter (exampleMatrix2x2 i) ∂(uniformRowMeasure (Fin 2)) := by
    have hpt : (fun i : Fin 2 ↦ ‖toLp 2 (exampleMatrix2x2 i)‖ ^ 2 •
        vecOuter (exampleMatrix2x2 i)) =
        fun i : Fin 2 ↦ (5 : ℝ) • vecOuter (exampleMatrix2x2 i) := by
      funext i
      rw [← rowNormSq_eq_norm_sq, rowNormSq_exampleMatrix2x2]
    rw [hpt, integral_smul]
  exact noiseless_sgd_expected_risk_le Measurable.of_discrete
    (Integrable.of_finite) hXY (by norm_num) h_fourth T

end Papers.arxiv_2606_29593
