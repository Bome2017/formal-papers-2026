module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332 (v1), https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2609_24332.DiffusionMaps

/-!
# Parsimonious Diffusion Maps, Leave-One-Out Local Linear Fitting, and Benchmark Witnesses

Formalization of the Parsimonious Diffusion Maps (PDMs) eigenvector selection framework on top of
`Papers.arxiv_2609_24332.DiffusionMaps` and `PaperLib.Statistics.LinearModel.MultipleOLS`,
proved under standard Lean axioms:

1. **Leave-one-out weighted local linear regression**: given $p$ previously retained eigenvectors
   $U : \mathrm{Fin}\,p \to \mathrm{Fin}\,M \to \mathbb{R}$ and localization scale
   $\epsilon_{\mathrm{reg}}$, we define the previous-coordinate snapshot vector
   $\mathbf{U}_{p,m} \in \mathbb{R}^p$, Gaussian localization weights
   $w_{mk} = \exp(-\|\mathbf{U}_{p,m} - \mathbf{U}_{p,k}\|_2^2 / \epsilon_{\mathrm{reg}}^2)$, the
   $(M - 1) \times (p + 1)$ leave-one-out design matrix $Z_m$ indexed by
   $\{k : \mathrm{Fin}\,M // k \ne m\} \times \mathrm{Option}(\mathrm{Fin}\,p)$, the diagonal weight
   matrix $W_m$, the weighted least-squares objective, the weighted normal matrix
   $Z_m^\top W_m Z_m$, and the closed-form estimator
   $(Z_m^\top W_m Z_m)^{-1} Z_m^\top W_m \mathbf{u}^{(-m)}$. Bridging via the square-root weighted
   design $W_m^{1/2} Z_m$ to `ProbabilityTheory.multipleOlsEstimate` yields positive
   semidefiniteness, equivalence between nonsingularity / positive definiteness of
   $Z_m^\top W_m Z_m$ and full column rank of $Z_m$, unique global optimality, scalar homogeneity,
   and exact recovery of affine combinations.
2. **Local linear fitting coefficient $r_i$ and parsimonious coordinate map**: leave-one-out
   fitted values, the normalized cross-validation residual ratio $r_i = \mathrm{llfCoeff}$,
   nonnegativity, scale invariance ($c \ne 0$), exact vanishing $r_i = 0$ on globally affine
   redundant eigenvectors whenever all leave-one-out Gram matrices are nonsingular, and the
   parsimoniously selected Diffusion Maps embedding with $t = 1$ diffusion-distance bounds.
3. **Concrete non-degenerate witnesses**: a 3-point non-collinear triangle in $\mathbb{R}^2$
   simultaneously witnessing positive definiteness, reversibility, spectral diffusion distance
   isometry, Nyström reproduction, and coincident-node singularity; and a 4-snapshot PDMs witness
   with nonsingular leave-one-out Gram matrices separating $r_i = 0$ on a redundant affine mode
   from $r_i > 0$ on an independent mode.

## Main declarations

* **Leave-one-out weighted least squares**: `prevEigVec`, `looRegWeight`, `looDesignMatrix`,
  `looWeightMatrix`, `affineParamVec`, `looWlsObj`, `looWeightedGram`, `looWlsEstimate`,
  `sqrtWeightedDesign`, `sqrtWeightedTarget`, `looWeightedGram_eq_gramMatrix`,
  `looWlsObj_eq_olsObjective`, `looWlsEstimate_eq_multipleOlsEstimate`,
  `posSemidef_looWeightedGram`, `isUnit_det_looWeightedGram_iff_injective`,
  `posDef_looWeightedGram_iff_injective`, `isMinOn_looWlsObj_iff_eq_looWlsEstimate`,
  `looWlsEstimate_smul`, `looWlsEstimate_affine`.
* **Local linear fitting & parsimonious embedding**: `looPrediction`, `looPrediction_smul`,
  `looPrediction_affine`, `llfCoeff`, `llfCoeff_nonneg`, `llfCoeff_smul`,
  `llfCoeff_eq_zero_of_affine`, `pdmSelectedEmbedding`,
  `norm_sq_pdmSelectedEmbedding_sub_le_diffusionDistSq_one`.
* **Concrete witnesses**: `diffusionMaps_triangle_witness`, `parsimoniousDiffusionMaps_llf_witness`.

## Source correspondence

* `paper.tex` (`arXiv:2609.24332v1`):
  - `\label{subsec:meth_PDMs}` (Section 2.4, leave-one-out weighted local linear regression and
    normal equations): `prevEigVec`, `looRegWeight`, `looDesignMatrix`, `looWeightMatrix`,
    `affineParamVec`, `looWlsObj`, `looWeightedGram`, `looWlsEstimate`,
    `isMinOn_looWlsObj_iff_eq_looWlsEstimate`, `looWlsEstimate_affine`.
  - `\label{eq:LLFc}` (Section 2.4, local linear fitting coefficient $r_i$): `looPrediction`,
    `llfCoeff`, `llfCoeff_nonneg`, `llfCoeff_smul`, `llfCoeff_eq_zero_of_affine`.
  - `\label{eq:DMsmap}` (Section 2.4, parsimonious coordinate map): `pdmSelectedEmbedding`,
    `norm_sq_pdmSelectedEmbedding_sub_le_diffusionDistSq_one`, `diffusionMaps_triangle_witness`,
    `parsimoniousDiffusionMaps_llf_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24332

noncomputable section

open Finset Function Matrix ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Leave-One-Out Weighted Local Linear Regression -/

section LeaveOneOutWLS
variable {M p : ℕ}

/-- Previous-eigenvector coordinate vector $\mathbf{U}_{p,m} = (U_{0,m}, \dots, U_{p-1,m}) \in
\mathbb{R}^p$ at snapshot $m$. -/
def prevEigVec (U : Fin p → Fin M → ℝ) (m : Fin M) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ U j m
lemma prevEigVec_def (U : Fin p → Fin M → ℝ) (m : Fin M) :
    prevEigVec U m = WithLp.toLp 2 fun j ↦ U j m := by rfl
@[simp, grind =] lemma prevEigVec_apply (U : Fin p → Fin M → ℝ) (m : Fin M) (j : Fin p) :
    prevEigVec U m j = U j m := by rfl

/-- Gaussian localization weight $w_{mk} = k_{\epsilon_{\mathrm{reg}}}(\mathbf{U}_{p,m},
\mathbf{U}_{p,k})$ in the space of previously retained eigenvectors. -/
def looRegWeight (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) : ℝ :=
  gaussianKernel εReg (prevEigVec U m) (prevEigVec U k)
lemma looRegWeight_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) :
    looRegWeight U εReg m k = gaussianKernel εReg (prevEigVec U m) (prevEigVec U k) := by rfl
@[simp, grind =] lemma looRegWeight_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) :
    looRegWeight U εReg m k = gaussianKernel εReg (prevEigVec U m) (prevEigVec U k) := by rfl

/-- Strict positivity $0 < w_{mk}$ of leave-one-out localization weights. -/
lemma looRegWeight_pos (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) :
    0 < looRegWeight U εReg m k := gaussianKernel_pos εReg _ _

/-- Upper bound $w_{mk} \le 1$ on leave-one-out localization weights. -/
lemma looRegWeight_le_one (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) :
    looRegWeight U εReg m k ≤ 1 := gaussianKernel_le_one εReg _ _

/-- Symmetry $w_{mk} = w_{km}$ of leave-one-out localization weights. -/
lemma looRegWeight_symm (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m k : Fin M) :
    looRegWeight U εReg m k = looRegWeight U εReg k m := gaussianKernel_symm εReg _ _

/-- Leave-one-out $(M - 1) \times (p + 1)$ design matrix $Z_m$ with rows indexed by
$\{k : \mathrm{Fin}\,M // k \ne m\}$ and columns $\mathrm{Option}(\mathrm{Fin}\,p)$ (`none` for
intercept $1$, `some j` for predictor $U_{j,k}$). -/
def looDesignMatrix (U : Fin p → Fin M → ℝ) (m : Fin M) :
    Matrix {k : Fin M // k ≠ m} (Option (Fin p)) ℝ :=
  Matrix.of fun k col ↦ Option.elim' 1 (fun j ↦ U j k.val) col
lemma looDesignMatrix_def (U : Fin p → Fin M → ℝ) (m : Fin M) :
    looDesignMatrix U m = Matrix.of fun k col ↦ Option.elim' 1 (fun j ↦ U j k.val) col := by rfl
@[simp, grind =] lemma looDesignMatrix_apply_none (U : Fin p → Fin M → ℝ) (m : Fin M)
    (k : {k : Fin M // k ≠ m}) : looDesignMatrix U m k none = 1 := by rfl
@[simp, grind =] lemma looDesignMatrix_apply_some (U : Fin p → Fin M → ℝ) (m : Fin M)
    (k : {k : Fin M // k ≠ m}) (j : Fin p) : looDesignMatrix U m k (some j) = U j k.val := by rfl

/-- Action of `looDesignMatrix U m` on a parameter vector $\theta : \mathrm{Option}(\mathrm{Fin}\,p)
\to \mathbb{R}$. -/
lemma looDesignMatrix_mulVec (U : Fin p → Fin M → ℝ) (m : Fin M) (θ : Option (Fin p) → ℝ)
    (k : {k : Fin M // k ≠ m}) :
    (looDesignMatrix U m *ᵥ θ) k = θ none + ∑ j : Fin p, θ (some j) * U j k.val := by
  rw [mulVec, dotProduct, Fintype.sum_option, looDesignMatrix_apply_none, one_mul]
  congr 1; exact sum_congr rfl fun j _ ↦ by rw [looDesignMatrix_apply_some, mul_comm]

/-- Leave-one-out diagonal localization weight matrix $W_m = \mathrm{diag}_{k \ne m}(w_{mk})$. -/
def looWeightMatrix (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    Matrix {k : Fin M // k ≠ m} {k : Fin M // k ≠ m} ℝ :=
  Matrix.diagonal fun k ↦ looRegWeight U εReg m k.val
lemma looWeightMatrix_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    looWeightMatrix U εReg m = Matrix.diagonal fun k ↦ looRegWeight U εReg m k.val := by rfl
@[simp, grind =] lemma looWeightMatrix_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M)
    (k l : {k : Fin M // k ≠ m}) :
    looWeightMatrix U εReg m k l = if k = l then looRegWeight U εReg m k.val else 0 := by
  rw [looWeightMatrix_def, diagonal_apply]

/-- Packing of intercept $\alpha \in \mathbb{R}$ and slope vector $\boldsymbol{\beta} \in
\mathbb{R}^p$ into $\mathrm{Option}(\mathrm{Fin}\,p) \to \mathbb{R}$. -/
def affineParamVec (α : ℝ) (β : Fin p → ℝ) : Option (Fin p) → ℝ := Option.elim' α β
lemma affineParamVec_def (α : ℝ) (β : Fin p → ℝ) : affineParamVec α β = Option.elim' α β := by rfl
lemma affineParamVec_apply (α : ℝ) (β : Fin p → ℝ) (col : Option (Fin p)) :
    affineParamVec α β col = Option.elim' α β col := by rfl
@[simp, grind =] lemma affineParamVec_none (α : ℝ) (β : Fin p → ℝ) :
    affineParamVec α β none = α := by rfl
@[simp, grind =] lemma affineParamVec_some (α : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    affineParamVec α β (some j) = β j := by rfl

/-- Evaluating `looDesignMatrix U m *ᵥ affineParamVec α β` recovers
$\alpha + \sum_{j=0}^{p-1} \beta_j U_{j,k}$. -/
theorem looDesignMatrix_mulVec_affineParamVec (U : Fin p → Fin M → ℝ) (m : Fin M) (α : ℝ)
    (β : Fin p → ℝ) (k : {k : Fin M // k ≠ m}) :
    (looDesignMatrix U m *ᵥ affineParamVec α β) k = α + ∑ j : Fin p, β j * U j k.val := by
  rw [looDesignMatrix_mulVec, affineParamVec_none]
  simp only [affineParamVec_some]

/-- Leave-one-out weighted least-squares objective
$\sum_{k \ne m} w_{mk} (u_k - (Z_m \theta)_k)^2$. -/
def looWlsObj (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M)
    (θ : Option (Fin p) → ℝ) : ℝ :=
  ∑ k : {k : Fin M // k ≠ m},
    looRegWeight U εReg m k.val * (u k.val - (looDesignMatrix U m *ᵥ θ) k) ^ 2
lemma looWlsObj_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) :
    looWlsObj U εReg u m = fun θ ↦ ∑ k : {k : Fin M // k ≠ m},
      looRegWeight U εReg m k.val * (u k.val - (looDesignMatrix U m *ᵥ θ) k) ^ 2 := by rfl
@[simp, grind =] lemma looWlsObj_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ)
    (m : Fin M) (θ : Option (Fin p) → ℝ) :
    looWlsObj U εReg u m θ = ∑ k : {k : Fin M // k ≠ m},
      looRegWeight U εReg m k.val * (u k.val - (looDesignMatrix U m *ᵥ θ) k) ^ 2 := by rfl

/-- Nonnegativity of the leave-one-out weighted least-squares objective. -/
lemma looWlsObj_nonneg (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M)
    (θ : Option (Fin p) → ℝ) : 0 ≤ looWlsObj U εReg u m θ :=
  sum_nonneg fun k _ ↦ mul_nonneg (looRegWeight_pos U εReg m k.val).le (sq_nonneg _)

/-- Explicit $(\alpha, \boldsymbol{\beta})$ expansion of `looWlsObj`. -/
theorem looWlsObj_affineParamVec (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M)
    (α : ℝ) (β : Fin p → ℝ) :
    looWlsObj U εReg u m (affineParamVec α β) =
      ∑ k : {k : Fin M // k ≠ m},
        looRegWeight U εReg m k.val * (u k.val - (α + ∑ j : Fin p, β j * U j k.val)) ^ 2 := by
  rw [looWlsObj_apply]
  exact sum_congr rfl fun k _ ↦ by rw [looDesignMatrix_mulVec_affineParamVec]

/-- Leave-one-out weighted normal matrix $Z_m^\top W_m Z_m$. -/
def looWeightedGram (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    Matrix (Option (Fin p)) (Option (Fin p)) ℝ :=
  (looDesignMatrix U m)ᵀ * looWeightMatrix U εReg m * looDesignMatrix U m
lemma looWeightedGram_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    looWeightedGram U εReg m =
      (looDesignMatrix U m)ᵀ * looWeightMatrix U εReg m * looDesignMatrix U m := by rfl
@[simp, grind =] lemma looWeightedGram_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M)
    (a b : Option (Fin p)) :
    looWeightedGram U εReg m a b = ∑ k : {k : Fin M // k ≠ m},
      looRegWeight U εReg m k.val * (looDesignMatrix U m k a * looDesignMatrix U m k b) := by
  rw [looWeightedGram_def, Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [looWeightMatrix_def, diagonal_mul, transpose_apply]; ring

/-- Closed-form leave-one-out weighted least-squares estimator
$\hat{\theta}_m = (Z_m^\top W_m Z_m)^{-1} Z_m^\top W_m \mathbf{u}^{(-m)}$. -/
def looWlsEstimate (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) :
    Option (Fin p) → ℝ :=
  (looWeightedGram U εReg m)⁻¹ *ᵥ
    ((looDesignMatrix U m)ᵀ *ᵥ (looWeightMatrix U εReg m *ᵥ fun k : {k : Fin M // k ≠ m} ↦ u k.val))
lemma looWlsEstimate_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) :
    looWlsEstimate U εReg u m = (looWeightedGram U εReg m)⁻¹ *ᵥ
      ((looDesignMatrix U m)ᵀ *ᵥ
        (looWeightMatrix U εReg m *ᵥ fun k : {k : Fin M // k ≠ m} ↦ u k.val)) := by rfl
@[simp, grind =] lemma looWlsEstimate_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ)
    (m : Fin M) (col : Option (Fin p)) :
    looWlsEstimate U εReg u m col = ((looWeightedGram U εReg m)⁻¹ *ᵥ
      ((looDesignMatrix U m)ᵀ *ᵥ
        (looWeightMatrix U εReg m *ᵥ fun k : {k : Fin M // k ≠ m} ↦ u k.val))) col := by rfl

/-- Square-root weighted design matrix $W_m^{1/2} Z_m$ bridging WLS to ordinary least squares. -/
def sqrtWeightedDesign (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    Matrix {k : Fin M // k ≠ m} (Option (Fin p)) ℝ :=
  Matrix.diagonal (fun k : {k : Fin M // k ≠ m} ↦ Real.sqrt (looRegWeight U εReg m k.val)) *
    looDesignMatrix U m
lemma sqrtWeightedDesign_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    sqrtWeightedDesign U εReg m =
      Matrix.diagonal (fun k : {k : Fin M // k ≠ m} ↦ Real.sqrt (looRegWeight U εReg m k.val)) *
        looDesignMatrix U m := by rfl
@[simp, grind =] lemma sqrtWeightedDesign_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M)
    (k : {k : Fin M // k ≠ m}) (col : Option (Fin p)) :
    sqrtWeightedDesign U εReg m k col =
      Real.sqrt (looRegWeight U εReg m k.val) * looDesignMatrix U m k col := by
  rw [sqrtWeightedDesign_def, diagonal_mul]

/-- Square-root weighted leave-one-out response vector $W_m^{1/2} \mathbf{u}^{(-m)}$. -/
def sqrtWeightedTarget (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M)
    (k : {k : Fin M // k ≠ m}) : ℝ :=
  Real.sqrt (looRegWeight U εReg m k.val) * u k.val
lemma sqrtWeightedTarget_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) :
    sqrtWeightedTarget U εReg u m =
      fun k : {k : Fin M // k ≠ m} ↦ Real.sqrt (looRegWeight U εReg m k.val) * u k.val := by rfl
@[simp, grind =] lemma sqrtWeightedTarget_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ)
    (m : Fin M) (k : {k : Fin M // k ≠ m}) :
    sqrtWeightedTarget U εReg u m k = Real.sqrt (looRegWeight U εReg m k.val) * u k.val := by rfl

private lemma sqrtWeightedDesign_mulVec (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M)
    (θ : Option (Fin p) → ℝ) (k : {k : Fin M // k ≠ m}) :
    (sqrtWeightedDesign U εReg m *ᵥ θ) k =
      Real.sqrt (looRegWeight U εReg m k.val) * (looDesignMatrix U m *ᵥ θ) k := by
  rw [sqrtWeightedDesign_def, ← mulVec_mulVec, mulVec_diagonal]

private lemma injective_sqrtWeightedDesign_mulVec_iff (U : Fin p → Fin M → ℝ) (εReg : ℝ)
    (m : Fin M) :
    Injective (sqrtWeightedDesign U εReg m).mulVec ↔ Injective (looDesignMatrix U m).mulVec := by
  refine ⟨fun hinj θ₁ θ₂ h ↦ hinj (funext fun k ↦ ?_),
    fun hinj θ₁ θ₂ h ↦ hinj (funext fun k ↦ ?_)⟩
  · rw [sqrtWeightedDesign_mulVec, sqrtWeightedDesign_mulVec, h]
  · have hk := congrFun h k
    rw [sqrtWeightedDesign_mulVec, sqrtWeightedDesign_mulVec] at hk
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (looRegWeight_pos U εReg m k.val)).ne' hk

/-- Bridge from `looWeightedGram` to `ProbabilityTheory.gramMatrix` of `sqrtWeightedDesign`. -/
theorem looWeightedGram_eq_gramMatrix (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    looWeightedGram U εReg m = ProbabilityTheory.gramMatrix (sqrtWeightedDesign U εReg m) := by
  ext a b
  simp only [looWeightedGram_apply, ProbabilityTheory.gramMatrix_apply, sqrtWeightedDesign_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  calc
    looRegWeight U εReg m k.val * (looDesignMatrix U m k a * looDesignMatrix U m k b)
      = (Real.sqrt (looRegWeight U εReg m k.val) * Real.sqrt (looRegWeight U εReg m k.val)) *
          (looDesignMatrix U m k a * looDesignMatrix U m k b) := by
        rw [Real.mul_self_sqrt (looRegWeight_pos U εReg m k.val).le]
    _ = Real.sqrt (looRegWeight U εReg m k.val) * looDesignMatrix U m k a *
          (Real.sqrt (looRegWeight U εReg m k.val) * looDesignMatrix U m k b) := by ring

/-- Bridge from `looWlsObj` to `ProbabilityTheory.olsObjective` of the square-root weighted pair. -/
theorem looWlsObj_eq_olsObjective (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M)
    (θ : Option (Fin p) → ℝ) :
    looWlsObj U εReg u m θ =
      ProbabilityTheory.olsObjective (sqrtWeightedDesign U εReg m)
        (sqrtWeightedTarget U εReg u m) θ := by
  rw [looWlsObj_apply, ProbabilityTheory.olsObjective_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sqrtWeightedTarget_apply, sqrtWeightedDesign_mulVec, ← mul_sub, mul_pow,
    Real.sq_sqrt (looRegWeight_pos U εReg m k.val).le]

/-- Bridge from `looWlsEstimate` to `ProbabilityTheory.multipleOlsEstimate`. -/
theorem looWlsEstimate_eq_multipleOlsEstimate (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ)
    (m : Fin M) :
    looWlsEstimate U εReg u m =
      ProbabilityTheory.multipleOlsEstimate (sqrtWeightedDesign U εReg m)
        (sqrtWeightedTarget U εReg u m) := by
  have hdiag : (looWeightMatrix U εReg m *ᵥ fun k : {k : Fin M // k ≠ m} ↦ u k.val) =
      fun k ↦ looRegWeight U εReg m k.val * u k.val :=
    funext fun k ↦ by rw [looWeightMatrix_def, mulVec_diagonal]
  rw [looWlsEstimate_def, ProbabilityTheory.multipleOlsEstimate_def, looWeightedGram_eq_gramMatrix,
    hdiag]
  congr 1
  ext col
  simp only [mulVec, dotProduct, transpose_apply, sqrtWeightedDesign_apply,
    sqrtWeightedTarget_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  calc
    looDesignMatrix U m k col * (looRegWeight U εReg m k.val * u k.val)
      = (Real.sqrt (looRegWeight U εReg m k.val) * Real.sqrt (looRegWeight U εReg m k.val)) *
          looDesignMatrix U m k col * u k.val := by
        rw [Real.mul_self_sqrt (looRegWeight_pos U εReg m k.val).le]; ring
    _ = Real.sqrt (looRegWeight U εReg m k.val) * looDesignMatrix U m k col *
          (Real.sqrt (looRegWeight U εReg m k.val) * u k.val) := by ring

/-- Unconditional positive semidefiniteness of the weighted normal matrix $Z_m^\top W_m Z_m$. -/
theorem posSemidef_looWeightedGram (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    (looWeightedGram U εReg m).PosSemidef := by
  rw [looWeightedGram_eq_gramMatrix]
  exact ProbabilityTheory.gramMatrix_posSemidef _

/-- Nonsingularity of $Z_m^\top W_m Z_m$ is equivalent to full column rank of $Z_m$. -/
theorem isUnit_det_looWeightedGram_iff_injective (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    IsUnit (looWeightedGram U εReg m).det ↔ Injective (looDesignMatrix U m).mulVec := by
  rw [looWeightedGram_eq_gramMatrix, ProbabilityTheory.isUnit_det_gramMatrix_iff_injective,
    injective_sqrtWeightedDesign_mulVec_iff]

/-- Positive definiteness of $Z_m^\top W_m Z_m$ is equivalent to full column rank of $Z_m$. -/
theorem posDef_looWeightedGram_iff_injective (U : Fin p → Fin M → ℝ) (εReg : ℝ) (m : Fin M) :
    (looWeightedGram U εReg m).PosDef ↔ Injective (looDesignMatrix U m).mulVec := by
  rw [looWeightedGram_eq_gramMatrix, ProbabilityTheory.posDef_gramMatrix_iff_injective,
    injective_sqrtWeightedDesign_mulVec_iff]

/-- **Unique global minimizer of leave-one-out WLS**: when $Z_m^\top W_m Z_m$ is nonsingular,
`looWlsEstimate U εReg u m` is the unique global minimizer of `looWlsObj U εReg u m` on
`Set.univ`. -/
theorem isMinOn_looWlsObj_iff_eq_looWlsEstimate (U : Fin p → Fin M → ℝ) (εReg : ℝ)
    (u : Fin M → ℝ) {m : Fin M} (hG : IsUnit (looWeightedGram U εReg m).det)
    (θ : Option (Fin p) → ℝ) :
    IsMinOn (looWlsObj U εReg u m) Set.univ θ ↔ θ = looWlsEstimate U εReg u m := by
  have hobj : looWlsObj U εReg u m =
      ProbabilityTheory.olsObjective (sqrtWeightedDesign U εReg m)
        (sqrtWeightedTarget U εReg u m) := funext (looWlsObj_eq_olsObjective U εReg u m)
  rw [looWeightedGram_eq_gramMatrix] at hG
  rw [hobj, looWlsEstimate_eq_multipleOlsEstimate,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG]

/-- Scalar homogeneity of `looWlsEstimate` in the target vector `u`. -/
theorem looWlsEstimate_smul (U : Fin p → Fin M → ℝ) (εReg : ℝ) (c : ℝ) (u : Fin M → ℝ)
    (m : Fin M) : looWlsEstimate U εReg (c • u) m = c • looWlsEstimate U εReg u m := by
  rw [looWlsEstimate_eq_multipleOlsEstimate, looWlsEstimate_eq_multipleOlsEstimate]
  have htarget : sqrtWeightedTarget U εReg (c • u) m = c • sqrtWeightedTarget U εReg u m := by
    ext k; simp only [sqrtWeightedTarget_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [htarget, ProbabilityTheory.multipleOlsEstimate_smul]

/-- **Exact affine parameter recovery**: if $Z_m^\top W_m Z_m$ is nonsingular and $u_k = \alpha +
\sum_j \beta_j U_{j,k}$ for all $k \ne m$, then `looWlsEstimate` recovers `affineParamVec α β`. -/
theorem looWlsEstimate_affine (U : Fin p → Fin M → ℝ) (εReg : ℝ) {u : Fin M → ℝ} {m : Fin M}
    (hG : IsUnit (looWeightedGram U εReg m).det) (α : ℝ) (β : Fin p → ℝ)
    (hu : ∀ k : Fin M, k ≠ m → u k = α + ∑ j : Fin p, β j * U j k) :
    looWlsEstimate U εReg u m = affineParamVec α β := by
  rw [looWeightedGram_eq_gramMatrix] at hG
  have htarget : sqrtWeightedTarget U εReg u m =
      sqrtWeightedDesign U εReg m *ᵥ affineParamVec α β := by
    ext k
    rw [sqrtWeightedTarget_apply, sqrtWeightedDesign_mulVec,
      looDesignMatrix_mulVec_affineParamVec, hu k.val k.property]
  rw [looWlsEstimate_eq_multipleOlsEstimate, htarget,
    ProbabilityTheory.multipleOlsEstimate_mulVec hG]

end LeaveOneOutWLS

/-! ### 2. Local Linear Fitting Coefficient and Parsimonious Selection -/

section LocalLinearFitting
variable {M p : ℕ}

/-- Out-of-fold local linear prediction $\hat{\alpha}_m + \hat{\boldsymbol{\beta}}_m^\top
\mathbf{U}_{p,m}$ of $u_m$ from the leave-one-out fit on $\{k \ne m\}$. -/
def looPrediction (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) : ℝ :=
  let θ := looWlsEstimate U εReg u m
  θ none + ∑ j : Fin p, θ (some j) * U j m
lemma looPrediction_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) (m : Fin M) :
    looPrediction U εReg u m =
      (let θ := looWlsEstimate U εReg u m; θ none + ∑ j : Fin p, θ (some j) * U j m) := by rfl
@[simp, grind =] lemma looPrediction_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ)
    (m : Fin M) :
    looPrediction U εReg u m =
      looWlsEstimate U εReg u m none +
        ∑ j : Fin p, looWlsEstimate U εReg u m (some j) * U j m := by rfl

/-- Homogeneity of `looPrediction` under scaling of `u`. -/
theorem looPrediction_smul (U : Fin p → Fin M → ℝ) (εReg : ℝ) (c : ℝ) (u : Fin M → ℝ)
    (m : Fin M) : looPrediction U εReg (c • u) m = c * looPrediction U εReg u m := by
  rw [looPrediction_apply, looPrediction_apply, looWlsEstimate_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- When $Z_m^\top W_m Z_m$ is nonsingular and $u$ is a global affine combination of $U$, the
leave-one-out prediction at $m$ equals $u_m$ identically. -/
theorem looPrediction_affine (U : Fin p → Fin M → ℝ) (εReg : ℝ) {u : Fin M → ℝ} {m : Fin M}
    (hG : IsUnit (looWeightedGram U εReg m).det) (α : ℝ) (β : Fin p → ℝ)
    (hu : ∀ k : Fin M, u k = α + ∑ j : Fin p, β j * U j k) :
    looPrediction U εReg u m = u m := by
  rw [looPrediction_apply, looWlsEstimate_affine U εReg hG α β (fun k _ ↦ hu k),
    affineParamVec_none]
  simp only [affineParamVec_some]
  exact (hu m).symm

/-- Normalized leave-one-out local linear fitting coefficient
$r_i = \sqrt{\sum_{m=1}^M (u_m - \hat{u}_m)^2 / \sum_{m=1}^M u_m^2}$. -/
def llfCoeff (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) : ℝ :=
  Real.sqrt ((∑ m : Fin M, (u m - looPrediction U εReg u m) ^ 2) / ∑ m : Fin M, u m ^ 2)
lemma llfCoeff_def (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) :
    llfCoeff U εReg u =
      Real.sqrt ((∑ m : Fin M, (u m - looPrediction U εReg u m) ^ 2) / ∑ m : Fin M, u m ^ 2) := by
  rfl
@[simp, grind =] lemma llfCoeff_apply (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) :
    llfCoeff U εReg u =
      Real.sqrt ((∑ m : Fin M, (u m - looPrediction U εReg u m) ^ 2) / ∑ m : Fin M, u m ^ 2) := by
  rfl

/-- Nonnegativity $0 \le r_i$ of the local linear fitting coefficient. -/
lemma llfCoeff_nonneg (U : Fin p → Fin M → ℝ) (εReg : ℝ) (u : Fin M → ℝ) :
    0 ≤ llfCoeff U εReg u := Real.sqrt_nonneg _

/-- Scale invariance of `llfCoeff`: rescaling eigenvector `u` by any $c \ne 0$ leaves $r_i$
unchanged. -/
theorem llfCoeff_smul (U : Fin p → Fin M → ℝ) (εReg : ℝ) {c : ℝ} (hc : c ≠ 0) (u : Fin M → ℝ) :
    llfCoeff U εReg (c • u) = llfCoeff U εReg u := by
  rw [llfCoeff_apply, llfCoeff_apply]
  congr 1
  have hnum : (∑ m : Fin M, ((c • u) m - looPrediction U εReg (c • u) m) ^ 2) =
      c ^ 2 * ∑ m : Fin M, (u m - looPrediction U εReg u m) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ by rw [looPrediction_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hden : (∑ m : Fin M, ((c • u) m) ^ 2) = c ^ 2 * ∑ m : Fin M, u m ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Exact vanishing of $r_i$ on affine-redundant modes**: if every leave-one-out weighted Gram
matrix is nonsingular and `u` is a global affine combination of the previously selected
eigenvectors `U`, then `llfCoeff U εReg u = 0`. -/
theorem llfCoeff_eq_zero_of_affine (U : Fin p → Fin M → ℝ) (εReg : ℝ) {u : Fin M → ℝ}
    (hG : ∀ m : Fin M, IsUnit (looWeightedGram U εReg m).det)
    (haff : ∃ (α : ℝ) (β : Fin p → ℝ), ∀ k : Fin M, u k = α + ∑ j : Fin p, β j * U j k) :
    llfCoeff U εReg u = 0 := by
  obtain ⟨α, β, hu⟩ := haff
  rw [llfCoeff_apply]
  have hnum : (∑ m : Fin M, (u m - looPrediction U εReg u m) ^ 2) = 0 := by
    refine sum_eq_zero fun m _ ↦ ?_
    rw [looPrediction_affine U εReg (hG m) α β hu, sub_self, sq, zero_mul]
  rw [hnum, zero_div, Real.sqrt_zero]

end LocalLinearFitting

section ParsimoniousEmbedding

/-- Parsimonious Diffusion Maps coordinate map retaining $d$ selected eigenmodes
`sel : Fin d → Fin M`: $\Phi_M(\mathbf{x}_m) = (\lambda_{\mathrm{sel}(1)} u_{\mathrm{sel}(1), m},
\dots, \lambda_{\mathrm{sel}(d)} u_{\mathrm{sel}(d), m})$. -/
def pdmSelectedEmbedding {M N d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (sel : Fin d → Fin M) (m : Fin M) : EuclideanSpace ℝ (Fin d) :=
  dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) m
lemma pdmSelectedEmbedding_def {M N d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (sel : Fin d → Fin M) (m : Fin M) :
    pdmSelectedEmbedding X ε sel m =
      dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) m := by rfl
@[simp, grind =] lemma pdmSelectedEmbedding_apply {M N d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) (sel : Fin d → Fin M) (m : Fin M) (l : Fin d) :
    pdmSelectedEmbedding X ε sel m l =
      dmEigenvalue X ε (sel l) * dmRightEigenvector X ε (sel l) m := by
  rw [pdmSelectedEmbedding_def, dmEmbedding_apply, Function.comp_apply, Function.comp_apply]

/-- For any injective parsimonious mode selection `sel : Fin d → Fin M`, squared Euclidean distance
in the retained PDMs latent space is bounded above by the $t = 1$ squared diffusion distance. -/
theorem norm_sq_pdmSelectedEmbedding_sub_le_diffusionDistSq_one {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) {sel : Fin d → Fin M} (hsel : Injective sel)
    (i j : Fin M) :
    ‖pdmSelectedEmbedding X ε sel i - pdmSelectedEmbedding X ε sel j‖ ^ 2 ≤
      diffusionDistSq X ε 1 i j :=
  norm_sq_dmEmbedding_sub_le_diffusionDistSq_one X ε hsel i j

end ParsimoniousEmbedding

/-! ### 3. Concrete Non-Degenerate Diffusion Maps and PDMs Witnesses -/

section Witnesses

/-- Concrete 3-point non-collinear triangle witness in $\mathbb{R}^2$ (`![0, 0]`, `![1, 0]`,
`![0, 1]`, $\epsilon = 1$) paired with a non-collapsed 3-snapshot cloud repeating one steady state
(`![0, 0]`, `![0, 0]`, `![1, 0]`, pairwise distances `0, 1, 1` with median `1 = ε > 0`), jointly
verifying strict positive definiteness, Markov stochasticity and reversibility, $t = 1$ spectral
diffusion distance isometry, exact Nyström in-sample reproduction, and singularity of
`dmSymMarkovMatrix` under repeated snapshots. -/
theorem diffusionMaps_triangle_witness :
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let X_dup : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    (gaussianAffinityMatrix X 1).PosDef ∧
      (dmSymMarkovMatrix X 1).PosDef ∧
      IsStochasticMatrix (dmMarkovMatrix X 1) ∧
      IsProbDist (dmStationaryDist X 1) ∧
      IsReversibleMeasure (dmMarkovMatrix X 1) (dmStationaryDist X 1) ∧
      (∀ i j : Fin 3,
        ‖dmEmbedding (dmEigenvalue X 1) (dmRightEigenvector X 1) i -
            dmEmbedding (dmEigenvalue X 1) (dmRightEigenvector X 1) j‖ ^ 2 =
          diffusionDistSq X 1 1 i j) ∧
      (∀ r i : Fin 3,
        nystromCoord X 1 (dmEigenvalue X 1 r) (dmRightEigenvector X 1 r) (X i) =
          dmRightEigenvector X 1 r i) ∧
      X_dup 0 = X_dup 1 ∧
      X_dup 0 ≠ X_dup 2 ∧
      (dmSymMarkovMatrix X_dup 1).PosSemidef ∧
      ¬ (dmSymMarkovMatrix X_dup 1).PosDef := by
  intro X X_dup
  have hX : Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      norm_num [X] at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      norm_num [X] at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · rfl
  have hdup_ne : X_dup 0 ≠ X_dup 2 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [X_dup] at h0
  refine ⟨posDef_gaussianAffinityMatrix X one_ne_zero hX,
    posDef_dmSymMarkovMatrix X one_ne_zero hX,
    isStochasticMatrix_dmMarkovMatrix X 1,
    isProbDist_dmStationaryDist X 1,
    isReversibleMeasure_dmMarkovMatrix_dmStationaryDist X 1,
    diffusionDistSq_one_eq_norm_sq_fullEmbedding X 1,
    nystromCoord_dmRightEigenvector_inSample X one_ne_zero hX,
    rfl, hdup_ne, posSemidef_dmSymMarkovMatrix X_dup 1,
    not_posDef_dmSymMarkovMatrix_of_eq X_dup 1 (i := 0) (j := 1) (by decide) rfl⟩

/-- Concrete 4-snapshot ($M = 4, p = 1$) Parsimonious Diffusion Maps witness with
$U_0 = (-1, 0, 1, 2)$ and $\epsilon_{\mathrm{reg}} = 1$, proving nonsingularity of all four
leave-one-out weighted Gram matrices, exact vanishing $r_i = 0$ on the redundant affine mode
$u_{\mathrm{red}, k} = 3 + 2 U_{0, k}$, and strict positivity $0 < r_i$ on the genuinely new
non-affine mode $u_{\mathrm{new}} = (0, 1, 0, 0)$. -/
theorem parsimoniousDiffusionMaps_llf_witness :
    let U : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![-1, 0, 1, 2]
    let u_red : Fin 4 → ℝ := fun k ↦ 3 + 2 * U 0 k
    let u_new : Fin 4 → ℝ := ![0, 1, 0, 0]
    (∀ m : Fin 4, IsUnit (looWeightedGram U 1 m).det) ∧
      llfCoeff U 1 u_red = 0 ∧
      0 < llfCoeff U 1 u_new := by
  intro U u_red u_new
  have hG : ∀ m : Fin 4, IsUnit (looWeightedGram U 1 m).det := by
    intro m
    rw [isUnit_det_looWeightedGram_iff_injective]
    intro θ₁ θ₂ hθ
    have row_eq (k : Fin 4) (hk : k ≠ m) :
        θ₁ none + θ₁ (some 0) * U 0 k = θ₂ none + θ₂ (some 0) * U 0 k := by
      have hk_eq := congrFun hθ ⟨k, hk⟩
      simpa only [looDesignMatrix_mulVec, Fin.sum_univ_one] using hk_eq
    have hpair : θ₁ none = θ₂ none ∧ θ₁ (some 0) = θ₂ (some 0) := by
      fin_cases m
      · have h1 := row_eq 1 (by decide)
        have h2 := row_eq 2 (by decide)
        norm_num [U] at h1 h2
        constructor <;> linarith
      · have h0 := row_eq 0 (by decide)
        have h2 := row_eq 2 (by decide)
        norm_num [U] at h0 h2
        constructor <;> linarith
      · have h0 := row_eq 0 (by decide)
        have h1 := row_eq 1 (by decide)
        norm_num [U] at h0 h1
        constructor <;> linarith
      · have h0 := row_eq 0 (by decide)
        have h1 := row_eq 1 (by decide)
        norm_num [U] at h0 h1
        constructor <;> linarith
    ext col
    cases col with
    | none => exact hpair.1
    | some j => fin_cases j; exact hpair.2
  have hred : llfCoeff U 1 u_red = 0 :=
    llfCoeff_eq_zero_of_affine U 1 hG ⟨3, fun _ ↦ 2, fun k ↦ by simp [u_red]⟩
  have hnew : 0 < llfCoeff U 1 u_new := by
    have htarget0 : (fun k : {k : Fin 4 // k ≠ 1} ↦ u_new k.val) = 0 := by
      ext ⟨k, hk⟩
      fin_cases k <;> simp [u_new] at hk ⊢
    have hest0 : looWlsEstimate U 1 u_new 1 = 0 := by
      rw [looWlsEstimate_def, htarget0, mulVec_zero, mulVec_zero, mulVec_zero]
    have hpred0 : looPrediction U 1 u_new 1 = 0 := by
      rw [looPrediction_apply, hest0]
      simp
    have hres1 : 1 ≤ ∑ m : Fin 4, (u_new m - looPrediction U 1 u_new m) ^ 2 := by
      calc
        (1 : ℝ) = (u_new 1 - looPrediction U 1 u_new 1) ^ 2 := by
          rw [hpred0]; norm_num [u_new]
        _ ≤ ∑ m : Fin 4, (u_new m - looPrediction U 1 u_new m) ^ 2 :=
          single_le_sum (f := fun m : Fin 4 ↦ (u_new m - looPrediction U 1 u_new m) ^ 2)
            (fun m _ ↦ sq_nonneg _) (mem_univ (1 : Fin 4))
    have hden1 : (∑ m : Fin 4, u_new m ^ 2) = 1 := by
      simp [Fin.sum_univ_four, u_new]
    rw [llfCoeff_apply, hden1, div_one]
    exact Real.sqrt_pos.mpr (zero_lt_one.trans_le hres1)
  exact ⟨hG, hred, hnew⟩

end Witnesses

end

end Papers.arxiv_2609_24332
