module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan D. Bindoff, "A Flat Connection: The
   Pooling Factor and the Geometry of Centring in Hierarchical MCMC", arXiv:2606.19655 (v1),
   https://arxiv.org/abs/2606.19655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Metric-Orthogonal Ehresmann Connection and Universal Flatness

This module formalizes the geometric framework and loop-conditional dependence diagnostic of
Aidan D. Bindoff, *"A Flat Connection: The Pooling Factor and the Geometry of Centring in
Hierarchical MCMC"* (`arXiv:2606.19655v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_19655.BaseVec`, `Papers.arxiv_2606_19655.FiberVec`,
  `Papers.arxiv_2606_19655.TotalSpace`, `Papers.arxiv_2606_19655.bundleProj`,
  `Papers.arxiv_2606_19655.bundleFiber`, `Papers.arxiv_2606_19655.IsBundleSection`,
  `Papers.arxiv_2606_19655.glmmBaseSpace`: Product parameter bundle structure
  $\pi : E = B \times \mathbb{R}^J \to B \subseteq \mathbb{R}^K$.
* `Papers.arxiv_2606_19655.blockMetricMatrix`, `Papers.arxiv_2606_19655.blockMetricPairing`,
  `Papers.arxiv_2606_19655.fiberScore`, `Papers.arxiv_2606_19655.observedGFF`,
  `Papers.arxiv_2606_19655.observedGBF`, `Papers.arxiv_2606_19655.observedGBF_add_likelihood`:
  Block Fisher/observed information metric and the prior-only separation of $G_{BF}$.
* `Papers.arxiv_2606_19655.ehresmannConnection`, `Papers.arxiv_2606_19655.horizontalLift`,
  `Papers.arxiv_2606_19655.verticalVec`, `Papers.arxiv_2606_19655.verticalResidual`,
  `Papers.arxiv_2606_19655.isGOrthogonal_vertical_iff_eq_horizontalLift`: The metric-orthogonal
  Ehresmann connection $A = -G_{FF}^{-1} G_{BF}$, horizontal-vertical tangent splitting, and
  characterization of horizontal lifts by $G$-orthogonality to vertical fiber directions.
* `Papers.arxiv_2606_19655.IsParallelTransport`,
  `Papers.arxiv_2606_19655.holonomyDisplacement`: Parallel transport ODE along a base curve and
  net holonomy displacement.
* `Papers.arxiv_2606_19655.scoreDifferentialLM`,
  `Papers.arxiv_2606_19655.scoreDifferential_horizontalLift_eq_zero`,
  `Papers.arxiv_2606_19655.ker_scoreDifferential_eq_horizontalSubspace`,
  `Papers.arxiv_2606_19655.finrank_ker_scoreDifferentialLM_eq`,
  `Papers.arxiv_2606_19655.hasDerivAt_score_along_transport_eq_zero`,
  `Papers.arxiv_2606_19655.score_eq_of_isParallelTransport`,
  `Papers.arxiv_2606_19655.holonomyDisplacement_eq_zero_of_flat`,
  `Papers.arxiv_2606_19655.flatTrivialisation`,
  `Papers.arxiv_2606_19655.fullEhresmannCurvature`,
  `Papers.arxiv_2606_19655.fullEhresmannCurvature_eq_zero`: Universal flatness of the
  metric-orthogonal Ehresmann connection (the fiber score is a vector first integral, horizontal
  distribution equals $\ker ds$ of rank $K$, holonomy around closed loops is trivial, global flat
  trivialisation via the score map, and identical vanishing of the full Ehresmann curvature tensor).
* `Papers.arxiv_2606_19655.linearisedConnection`,
  `Papers.arxiv_2606_19655.linearisedCurvature`,
  `Papers.arxiv_2606_19655.linearisedCurvature2D`,
  `Papers.arxiv_2606_19655.stokesHolonomyPrediction`: Fiber-frozen linearised connection,
  exterior-derivative curvature, and Stokes area approximation.
* `Papers.arxiv_2606_19655.IsLoopPair`, `Papers.arxiv_2606_19655.loopTightnessWeight`,
  `Papers.arxiv_2606_19655.wlsDependenceCoeff`, `Papers.arxiv_2606_19655.diagTransportMatrix`,
  `Papers.arxiv_2606_19655.meanDependenceCoeff`, `Papers.arxiv_2606_19655.frobeniusDeviation`:
  Loop-conditional dependence diagnostic, ridge-regularized weighted least squares estimator, and
  scalar summaries.

## Source correspondence

* Section 3.1 (`\label{sec:geometry}`, Figure 1(a) `\label{fig:geometry_intro}`): `BaseVec`,
  `FiberVec`, `TotalSpace`, `bundleProj`, `bundleFiber`,
  `bundleFiberEquiv`, `IsBundleSection`, `glmmBaseSpace`.
* Section 3.2 (Equations 1–2):
  `blockMetricMatrix`, `blockMetricMatrix_isSymm`, `blockMetricPairing`,
  `blockMetricPairing_vertical_right`, `fiberScore`, `observedGFF`, `observedGBF`,
  `observedGBF_add_likelihood`.
* Section 3.3 (Definition 1, Equation 3, Figure 1(c)
  `\label{fig:intro_connection}`): `ehresmannConnection`, `horizontalLift`, `verticalVec`,
  `verticalResidual`, `horizontalLift_add_verticalResidual`,
  `isGOrthogonal_vertical_iff_eq_horizontalLift`.
* Section 3.5 (Definition 2, Equation 4, Figure 1(b)
  `\label{fig:intro_holonomy}`): `IsParallelTransport`, `holonomyDisplacement`.
* Section 3.6 (Proposition 1):
  `scoreDifferentialLM`, `scoreDifferential_horizontalLift_eq_zero`,
  `ker_scoreDifferential_eq_horizontalSubspace`, `horizontalSubspaceEquiv`,
  `finrank_horizontalSubspace_eq`, `finrank_ker_scoreDifferentialLM_eq`,
  `hasDerivAt_score_along_transport_eq_zero`, `score_eq_of_isParallelTransport`,
  `holonomyDisplacement_eq_zero_of_flat`, `flatTrivialisation`, `flatTrivialisation_injective`,
  `flatTrivialisation_bijective`, `fderiv_flatTrivialisation_horizontalLift`,
  `fullEhresmannCurvature`, `fullEhresmannCurvature_eq_zero`.
* Section 3.7 (`\label{sec:linearised_curvature}`, Equations 6–7): `linearisedConnection`,
  `linearisedCurvature`,
  `fullEhresmannCurvature_eq_linearisedCurvature_add_vertical`, `linearisedCurvature2D`,
  `stokesHolonomyPrediction`.
* Section 4 (`\label{sec:diagnostic}`, Equation 8): `IsLoopPair`,
  `loopTightnessWeight`, `wlsDependenceCoeff`, `diagTransportMatrix`, `meanDependenceCoeff`,
  `frobeniusDeviationSq`, `frobeniusDeviation`, `wlsDependenceDenom_pos`,
  `wlsDependenceCoeff_zero_right`, `wlsDependenceCoeff_self_bounds`, `frobeniusDeviation_zero`,
  `frobeniusDeviation_one`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2606_19655

/-! ### Product Parameter Bundle Structure -/

/-- The $K$-dimensional base space vector type $\mathbb{R}^K$ representing hyperparameters
$\theta$. -/
abbrev BaseVec (K : ℕ) : Type := Fin K → ℝ

/-- The $J$-dimensional fiber vector type $\mathbb{R}^J$ representing group-level parameters
$\alpha$. -/
abbrev FiberVec (J : ℕ) : Type := Fin J → ℝ

/-- The joint parameter space $E = \mathbb{R}^K \times \mathbb{R}^J$ combining base and fiber
coordinates $(\theta, \alpha)$. -/
abbrev TotalSpace (K J : ℕ) : Type := BaseVec K × FiberVec J

/-- The bundle projection $\pi : E \to \mathbb{R}^K$ mapping $(\theta, \alpha)$ to its base
coordinate $\theta$. -/
def bundleProj {K J : ℕ} (p : TotalSpace K J) : BaseVec K := p.1

theorem bundleProj_def {K J : ℕ} (p : TotalSpace K J) : bundleProj p = p.1 := by rfl

@[simp, grind =]
theorem bundleProj_apply {K J : ℕ} (p : TotalSpace K J) : bundleProj p = p.1 := by rfl

theorem bundleProj_mk {K J : ℕ} (θ : BaseVec K) (α : FiberVec J) : bundleProj (θ, α) = θ := by rfl

/-- The fiber $F_\theta = \pi^{-1}(\{\theta\})$ over a base point $\theta \in \mathbb{R}^K$. -/
def bundleFiber {K J : ℕ} (θ : BaseVec K) : Set (TotalSpace K J) := bundleProj ⁻¹' {θ}

theorem bundleFiber_def {K J : ℕ} (θ : BaseVec K) :
    bundleFiber (J := J) θ = bundleProj ⁻¹' {θ} := by rfl

@[simp, grind =]
theorem mem_bundleFiber_iff {K J : ℕ} (θ : BaseVec K) (p : TotalSpace K J) :
    p ∈ bundleFiber θ ↔ p.1 = θ := by rfl

/-- Canonical identification $F_\theta \simeq \mathbb{R}^J$ of the fiber over $\theta$ with the
fiber vector space. -/
def bundleFiberEquiv {K J : ℕ} (θ : BaseVec K) : bundleFiber (J := J) θ ≃ FiberVec J where
  toFun p := p.1.2
  invFun α := ⟨(θ, α), rfl⟩
  left_inv p := by
    ext : 1
    exact Prod.ext (p.2 : p.1.1 = θ).symm rfl
  right_inv _ := rfl

@[simp, grind =]
theorem bundleFiberEquiv_apply {K J : ℕ} (θ : BaseVec K) (p : bundleFiber (J := J) θ) :
    bundleFiberEquiv θ p = p.1.2 := by rfl

@[simp, grind =]
theorem bundleFiberEquiv_symm_apply {K J : ℕ} (θ : BaseVec K) (α : FiberVec J) :
    ((bundleFiberEquiv θ).symm α : TotalSpace K J) = (θ, α) := by rfl

/-- A map $s : \mathbb{R}^K \to E$ is a section over $B \subseteq \mathbb{R}^K$ if
$\pi(s(\theta)) = \theta$ for all $\theta \in B$. -/
def IsBundleSection {K J : ℕ} (B : Set (BaseVec K)) (s : BaseVec K → TotalSpace K J) : Prop :=
  ∀ θ ∈ B, bundleProj (s θ) = θ

theorem isBundleSection_def {K J : ℕ} (B : Set (BaseVec K)) (s : BaseVec K → TotalSpace K J) :
    IsBundleSection B s = ∀ θ ∈ B, bundleProj (s θ) = θ := by rfl

@[simp, grind =]
theorem isBundleSection_iff {K J : ℕ} (B : Set (BaseVec K)) (s : BaseVec K → TotalSpace K J) :
    IsBundleSection B s ↔ ∀ θ ∈ B, (s θ).1 = θ := by rfl

theorem mem_bundleFiber_of_isBundleSection {K J : ℕ} {B : Set (BaseVec K)}
    {s : BaseVec K → TotalSpace K J} (hs : IsBundleSection B s) {θ : BaseVec K} (hθ : θ ∈ B) :
    s θ ∈ bundleFiber θ := by exact hs θ hθ

/-- Graph section $\theta \mapsto (\theta, f(\theta))$ determined by a fiber assignment
$f : \mathbb{R}^K \to \mathbb{R}^J$. -/
def mkBundleSection {K J : ℕ} (f : BaseVec K → FiberVec J) (θ : BaseVec K) : TotalSpace K J :=
  (θ, f θ)

@[simp, grind =]
theorem mkBundleSection_apply {K J : ℕ} (f : BaseVec K → FiberVec J) (θ : BaseVec K) :
    mkBundleSection f θ = (θ, f θ) := by rfl

theorem isBundleSection_mkBundleSection {K J : ℕ} (B : Set (BaseVec K))
    (f : BaseVec K → FiberVec J) : IsBundleSection B (mkBundleSection f) := by
  intro _ _; rfl

/-- The canonical two-parameter GLMM base space
$B = \{(\mu, \sigma) \in \mathbb{R}^2 : \sigma > 0\}$. -/
def glmmBaseSpace : Set (ℝ × ℝ) := {θ : ℝ × ℝ | 0 < θ.2}

theorem glmmBaseSpace_def : glmmBaseSpace = {θ : ℝ × ℝ | 0 < θ.2} := by rfl

@[simp, grind =]
theorem mem_glmmBaseSpace_iff (θ : ℝ × ℝ) : θ ∈ glmmBaseSpace ↔ 0 < θ.2 := by rfl

/-! ### Fisher Metric Block Structure and Observed Information -/

/-- The $(K + J) \times (K + J)$ block Fisher/observed information matrix assembled from base block
$G_{BB} \in \mathbb{R}^{K \times K}$, base-fiber coupling block
$G_{BF} \in \mathbb{R}^{J \times K}$, and fiber block $G_{FF} \in \mathbb{R}^{J \times J}$. -/
def blockMetricMatrix {K J : ℕ} (G_BB : Matrix (Fin K) (Fin K) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) (G_FF : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin K ⊕ Fin J) (Fin K ⊕ Fin J) ℝ :=
  Matrix.fromBlocks G_BB G_BF.transpose G_BF G_FF

theorem blockMetricMatrix_def {K J : ℕ} (G_BB : Matrix (Fin K) (Fin K) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) (G_FF : Matrix (Fin J) (Fin J) ℝ) :
    blockMetricMatrix G_BB G_BF G_FF = Matrix.fromBlocks G_BB G_BF.transpose G_BF G_FF := by rfl

/-- The block metric matrix is symmetric whenever the diagonal blocks $G_{BB}$ and $G_{FF}$ are
symmetric. -/
theorem blockMetricMatrix_isSymm {K J : ℕ} {G_BB : Matrix (Fin K) (Fin K) ℝ}
    {G_BF : Matrix (Fin J) (Fin K) ℝ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hBB : G_BB.IsSymm) (hFF : G_FF.IsSymm) : (blockMetricMatrix G_BB G_BF G_FF).IsSymm := by
  rw [Matrix.IsSymm, blockMetricMatrix, Matrix.fromBlocks_transpose, hBB.eq, hFF.eq,
    Matrix.transpose_transpose]

/-- The quadratic bilinear form on the total tangent space $\mathbb{R}^K \times \mathbb{R}^J$
induced by the block metric matrix:
$u_B^\top G_{BB} v_B + u_B^\top G_{BF}^\top v_F + u_F^\top G_{BF} v_B + u_F^\top G_{FF} v_F$. -/
def blockMetricPairing {K J : ℕ} (G_BB : Matrix (Fin K) (Fin K) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) (G_FF : Matrix (Fin J) (Fin J) ℝ)
    (u v : TotalSpace K J) : ℝ :=
  dotProduct u.1 (G_BB.mulVec v.1) + dotProduct u.1 (G_BF.transpose.mulVec v.2) +
    dotProduct u.2 (G_BF.mulVec v.1) + dotProduct u.2 (G_FF.mulVec v.2)

theorem blockMetricPairing_def {K J : ℕ} (G_BB : Matrix (Fin K) (Fin K) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) (G_FF : Matrix (Fin J) (Fin J) ℝ)
    (u v : TotalSpace K J) :
    blockMetricPairing G_BB G_BF G_FF u v =
      dotProduct u.1 (G_BB.mulVec v.1) + dotProduct u.1 (G_BF.transpose.mulVec v.2) +
        dotProduct u.2 (G_BF.mulVec v.1) + dotProduct u.2 (G_FF.mulVec v.2) := by rfl

/-- Pairing a total-space vector $(v_B, v_F)$ against a vertical fiber vector $(0, w_F)$ under a
symmetric fiber block $G_{FF}$ reduces to the fiber inner product
$\langle G_{BF} v_B + G_{FF} v_F, w_F \rangle$. -/
theorem blockMetricPairing_vertical_right {K J : ℕ} (G_BB : Matrix (Fin K) (Fin K) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hFF : G_FF.IsSymm) (v_B : BaseVec K) (v_F w_F : FiberVec J) :
    blockMetricPairing G_BB G_BF G_FF (v_B, v_F) (0, w_F) =
      dotProduct (G_BF.mulVec v_B + G_FF.mulVec v_F) w_F := by
  simp only [blockMetricPairing, Matrix.mulVec_zero, dotProduct_zero, zero_add, add_zero]
  have h1 : dotProduct v_B (G_BF.transpose.mulVec w_F) = dotProduct (G_BF.mulVec v_B) w_F := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : dotProduct v_F (G_FF.mulVec w_F) = dotProduct (G_FF.mulVec v_F) w_F := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hFF.eq]
  rw [h1, h2, add_dotProduct]

/-- The continuous linear fiber differential $d_\alpha \ell(\theta, \alpha)$ of a log-posterior
$\ell : \mathbb{R}^K \to \mathbb{R}^J \to \mathbb{R}$. -/
noncomputable def fiberScoreCLM {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) : FiberVec J →L[ℝ] ℝ :=
  fderiv ℝ (fun α' ↦ ℓ θ α') α

theorem fiberScoreCLM_def {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) : fiberScoreCLM ℓ θ α = fderiv ℝ (fun α' ↦ ℓ θ α') α := by rfl

/-- The coordinate fiber score vector $s(\theta, \alpha) = \partial_\alpha \ell(\theta, \alpha) \in
\mathbb{R}^J$ extracted by evaluating the fiber Fréchet derivative on standard basis vectors. -/
noncomputable def fiberScore {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) : FiberVec J :=
  fun j ↦ fderiv ℝ (fun α' ↦ ℓ θ α') α (Pi.single j 1)

theorem fiberScore_def {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) :
    fiberScore ℓ θ α = fun j ↦ fderiv ℝ (fun α' ↦ ℓ θ α') α (Pi.single j 1) := by rfl

@[simp, grind =]
theorem fiberScore_apply {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j : Fin J) :
    fiberScore ℓ θ α j = fderiv ℝ (fun α' ↦ ℓ θ α') α (Pi.single j 1) := by rfl

/-- The observed fiber information matrix block
$G_{FF}(\theta, \alpha) = -\partial_\alpha^2 \ell(\theta, \alpha) \in \mathbb{R}^{J \times J}$. -/
noncomputable def observedGFF {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j l ↦ -fderiv ℝ (fun α' ↦ fiberScore ℓ θ α' j) α (Pi.single l 1)

theorem observedGFF_def {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) :
    observedGFF ℓ θ α =
      Matrix.of fun j l ↦ -fderiv ℝ (fun α' ↦ fiberScore ℓ θ α' j) α (Pi.single l 1) := by rfl

@[simp, grind =]
theorem observedGFF_apply {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j l : Fin J) :
    observedGFF ℓ θ α j l = -fderiv ℝ (fun α' ↦ fiberScore ℓ θ α' j) α (Pi.single l 1) := by rfl

/-- The observed off-diagonal base-fiber coupling block
$G_{BF}(\theta, \alpha) = -\partial_\theta \partial_\alpha \ell(\theta, \alpha) \in
\mathbb{R}^{J \times K}$. -/
noncomputable def observedGBF {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) : Matrix (Fin J) (Fin K) ℝ :=
  Matrix.of fun j k ↦ -fderiv ℝ (fun θ' ↦ fiberScore ℓ θ' α j) θ (Pi.single k 1)

theorem observedGBF_def {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) :
    observedGBF ℓ θ α =
      Matrix.of fun j k ↦ -fderiv ℝ (fun θ' ↦ fiberScore ℓ θ' α j) θ (Pi.single k 1) := by rfl

@[simp, grind =]
theorem observedGBF_apply {K J : ℕ} (ℓ : BaseVec K → FiberVec J → ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j : Fin J) (k : Fin K) :
    observedGBF ℓ θ α j k = -fderiv ℝ (fun θ' ↦ fiberScore ℓ θ' α j) θ (Pi.single k 1) := by rfl

/-- When the log-posterior decomposes as $\ell(\theta, \alpha) = \ell_{\mathrm{lik}}(\alpha) +
\ell_{\mathrm{prior}}(\theta, \alpha)$ with a hyperparameter-independent likelihood, the fiber
score splits additively into the likelihood score and the prior score. -/
theorem fiberScore_add_likelihood {K J : ℕ} (ℓ_lik : FiberVec J → ℝ)
    (ℓ_prior : BaseVec K → FiberVec J → ℝ) (θ : BaseVec K) (α : FiberVec J)
    (hlik : DifferentiableAt ℝ ℓ_lik α)
    (hprior : DifferentiableAt ℝ (fun α' ↦ ℓ_prior θ α') α) :
    fiberScore (fun θ' α' ↦ ℓ_lik α' + ℓ_prior θ' α') θ α =
      fiberScore (fun _ α' ↦ ℓ_lik α') θ α + fiberScore ℓ_prior θ α := by
  ext j
  simp only [fiberScore, Pi.add_apply]
  have hadd := (hlik.hasFDerivAt.add hprior.hasFDerivAt).fderiv
  change (fderiv ℝ (ℓ_lik + fun α' ↦ ℓ_prior θ α') α) (Pi.single j 1) = _
  rw [hadd, add_apply]

/-- Because the likelihood $\ell_{\mathrm{lik}}(\alpha)$ does not depend on the base parameters
$\theta$, the off-diagonal coupling block $G_{BF}$ depends solely on the prior
$\ell_{\mathrm{prior}}(\theta, \alpha)$. -/
theorem observedGBF_add_likelihood {K J : ℕ} (ℓ_lik : FiberVec J → ℝ)
    (ℓ_prior : BaseVec K → FiberVec J → ℝ) (θ : BaseVec K) (α : FiberVec J)
    (hlik : DifferentiableAt ℝ ℓ_lik α)
    (hprior : ∀ θ' : BaseVec K, DifferentiableAt ℝ (fun α' ↦ ℓ_prior θ' α') α) :
    observedGBF (fun θ' α' ↦ ℓ_lik α' + ℓ_prior θ' α') θ α = observedGBF ℓ_prior θ α := by
  ext j k
  simp only [observedGBF_apply, neg_inj]
  have hfun : (fun θ' ↦ fiberScore (fun θ'' α' ↦ ℓ_lik α' + ℓ_prior θ'' α') θ' α j) =
      fun θ' ↦ fderiv ℝ ℓ_lik α (Pi.single j 1) + fiberScore ℓ_prior θ' α j := by
    ext θ'
    exact congr_fun (fiberScore_add_likelihood ℓ_lik ℓ_prior θ' α hlik (hprior θ')) j
  rw [hfun, fderiv_const_add]

/-! ### The Metric-Orthogonal Ehresmann Connection -/

/-- The metric-orthogonal Ehresmann connection matrix $A = -G_{FF}^{-1} G_{BF} \in
\mathbb{R}^{J \times K}$. -/
noncomputable def ehresmannConnection {K J : ℕ} (G_FF : Matrix (Fin J) (Fin J) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) : Matrix (Fin J) (Fin K) ℝ :=
  -G_FF⁻¹ * G_BF

theorem ehresmannConnection_def {K J : ℕ} (G_FF : Matrix (Fin J) (Fin J) ℝ)
    (G_BF : Matrix (Fin J) (Fin K) ℝ) : ehresmannConnection G_FF G_BF = -G_FF⁻¹ * G_BF := by rfl

/-- When $G_{FF}$ is nonsingular, $G_{FF} A = -G_{BF}$. -/
theorem mul_ehresmannConnection {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) :
    G_FF * ehresmannConnection G_FF G_BF = -G_BF := by
  rw [ehresmannConnection, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv G_FF hG, Matrix.one_mul]

/-- When $G_{FF}$ is nonsingular, $G_{FF} (A v_B) = -G_{BF} v_B$ for every base vector $v_B$. -/
theorem mulVec_ehresmannConnection {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    G_FF.mulVec ((ehresmannConnection G_FF G_BF).mulVec v_B) = -(G_BF.mulVec v_B) := by
  rw [Matrix.mulVec_mulVec, mul_ehresmannConnection hG, Matrix.neg_mulVec]

/-- For nonsingular $G_{FF}$, the balance equation $G_{BF} v_B + G_{FF} v_F = 0$ has the unique
solution $v_F = A v_B$. -/
theorem eq_ehresmannConnection_mulVec_iff {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ)
    (v_B : BaseVec K) (v_F : FiberVec J) :
    G_BF.mulVec v_B + G_FF.mulVec v_F = 0 ↔
      v_F = (ehresmannConnection G_FF G_BF).mulVec v_B := by
  constructor
  · intro h
    have h2 := congr_arg G_FF⁻¹.mulVec (eq_neg_of_add_eq_zero_right h)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G_FF hG, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h2
    rw [h2, ehresmannConnection, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  · intro h
    rw [h, mulVec_ehresmannConnection hG, add_neg_cancel]

/-- The horizontal lift $\tilde{v} = (v_B, A v_B) \in \mathbb{R}^K \times \mathbb{R}^J$ of a base
tangent vector $v_B \in \mathbb{R}^K$. -/
def horizontalLift {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) : TotalSpace K J :=
  (v_B, A.mulVec v_B)

theorem horizontalLift_def {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    horizontalLift A v_B = (v_B, A.mulVec v_B) := by rfl

@[simp, grind =]
theorem horizontalLift_fst {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    (horizontalLift A v_B).1 = v_B := by rfl

@[simp, grind =]
theorem horizontalLift_snd {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    (horizontalLift A v_B).2 = A.mulVec v_B := by rfl

theorem bundleProj_horizontalLift {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    bundleProj (horizontalLift A v_B) = v_B := by rfl

/-- The horizontal lift as an $\mathbb{R}$-linear map $\mathbb{R}^K \toₗ[\mathbb{R}] E$. -/
def horizontalLiftLM {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) : BaseVec K →ₗ[ℝ] TotalSpace K J where
  toFun := horizontalLift A
  map_add' u v := Prod.ext rfl (Matrix.mulVec_add A u v)
  map_smul' c u := Prod.ext rfl (Matrix.mulVec_smul A c u)

@[simp, grind =]
theorem horizontalLiftLM_apply {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    horizontalLiftLM A v_B = horizontalLift A v_B := by rfl

theorem horizontalLiftLM_injective {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) :
    Function.Injective (horizontalLiftLM A) := fun _ _ h ↦ congr_arg Prod.fst h

/-- Embedding of a fiber vector $w_F \in \mathbb{R}^J$ as a vertical tangent vector
$(0, w_F) \in \mathbb{R}^K \times \mathbb{R}^J$. -/
def verticalVec {K J : ℕ} (w_F : FiberVec J) : TotalSpace K J := (0, w_F)

theorem verticalVec_def {K J : ℕ} (w_F : FiberVec J) : verticalVec (K := K) w_F = (0, w_F) := by rfl

theorem bundleProj_verticalVec {K J : ℕ} (w_F : FiberVec J) :
    bundleProj (verticalVec (K := K) w_F) = 0 := by rfl

/-- The vertical residual $X^V = X_F - A X_B \in \mathbb{R}^J$ of a total-space proposal vector
$X = (X_B, X_F)$. -/
def verticalResidual {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (X : TotalSpace K J) : FiberVec J :=
  X.2 - A.mulVec X.1

theorem verticalResidual_def {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) (X : TotalSpace K J) :
    verticalResidual A X = X.2 - A.mulVec X.1 := by rfl

/-- Every total-space tangent vector $X$ decomposes uniquely as the sum of the horizontal lift of
its base projection and its vertical residual. -/
@[simp]
theorem horizontalLift_add_verticalResidual {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ)
    (X : TotalSpace K J) : horizontalLift A X.1 + verticalVec (verticalResidual A X) = X := by
  ext : 1
  · exact add_zero X.1
  · exact add_sub_cancel (A.mulVec X.1) X.2

@[simp, grind =]
theorem verticalResidual_horizontalLift {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ)
    (v_B : BaseVec K) : verticalResidual A (horizontalLift A v_B) = 0 := by
  exact sub_self (A.mulVec v_B)

theorem verticalResidual_eq_zero_iff {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ)
    (X : TotalSpace K J) : verticalResidual A X = 0 ↔ X = horizontalLift A X.1 := by
  rw [verticalResidual, sub_eq_zero]
  exact ⟨fun h ↦ Prod.ext rfl h, fun h ↦ congr_arg Prod.snd h⟩

/-- Under a symmetric nonsingular fiber block $G_{FF}$, a total-space tangent vector $(v_B, v_F)$
is $G$-orthogonal to all vertical fiber vectors $(0, w_F)$ if and only if it equals the horizontal
lift $(v_B, A v_B)$ with $A = -G_{FF}^{-1} G_{BF}$. -/
theorem isGOrthogonal_vertical_iff_eq_horizontalLift {K J : ℕ}
    (G_BB : Matrix (Fin K) (Fin K) ℝ) (G_BF : Matrix (Fin J) (Fin K) ℝ)
    {G_FF : Matrix (Fin J) (Fin J) ℝ} (hSymm : G_FF.IsSymm) (hDet : IsUnit G_FF.det)
    (v_B : BaseVec K) (v_F : FiberVec J) :
    (∀ w_F : FiberVec J, blockMetricPairing G_BB G_BF G_FF (v_B, v_F) (0, w_F) = 0) ↔
      (v_B, v_F) = horizontalLift (ehresmannConnection G_FF G_BF) v_B := by
  have horth : (∀ w_F : FiberVec J, blockMetricPairing G_BB G_BF G_FF (v_B, v_F) (0, w_F) = 0) ↔
      G_BF.mulVec v_B + G_FF.mulVec v_F = 0 := by
    constructor
    · intro h
      ext j
      have hj := h (Pi.single j 1)
      rwa [blockMetricPairing_vertical_right G_BB G_BF hSymm, dotProduct_single, mul_one] at hj
    · intro h w_F
      rw [blockMetricPairing_vertical_right G_BB G_BF hSymm, h, zero_dotProduct]
  rw [horth, eq_ehresmannConnection_mulVec_iff hDet]
  exact ⟨fun h ↦ Prod.ext rfl h, fun h ↦ congr_arg Prod.snd h⟩

/-! ### Parallel Transport and Holonomy -/

/-- A fiber path $\alpha : \mathbb{R} \to \mathbb{R}^J$ is the parallel transport of $\alpha_0$
along a base path $\gamma : \mathbb{R} \to \mathbb{R}^K$ on $[0, 1]$ under a connection field $A$
if $\alpha(0) = \alpha_0$ and $\dot{\alpha}(t) = A(\gamma(t), \alpha(t)) \dot{\gamma}(t)$ for all
$t \in [0, 1]$. -/
def IsParallelTransport {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (γ : ℝ → BaseVec K) (α : ℝ → FiberVec J) (α₀ : FiberVec J) : Prop :=
  α 0 = α₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin J,
    HasDerivAt (fun τ ↦ α τ j)
      (((A (γ t) (α t)).mulVec (fun k ↦ deriv (fun τ ↦ γ τ k) t)) j) t

theorem isParallelTransport_def {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (γ : ℝ → BaseVec K) (α : ℝ → FiberVec J) (α₀ : FiberVec J) :
    IsParallelTransport A γ α α₀ =
      (α 0 = α₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin J,
        HasDerivAt (fun τ ↦ α τ j)
          (((A (γ t) (α t)).mulVec (fun k ↦ deriv (fun τ ↦ γ τ k) t)) j) t) := by rfl

/-- The net holonomy displacement $\Delta \alpha = \alpha(1) - \alpha_0 \in \mathbb{R}^J$ after
traversing a base curve on $[0, 1]$. -/
def holonomyDisplacement {J : ℕ} (α : ℝ → FiberVec J) (α₀ : FiberVec J) : FiberVec J := α 1 - α₀

theorem holonomyDisplacement_def {J : ℕ} (α : ℝ → FiberVec J) (α₀ : FiberVec J) :
    holonomyDisplacement α α₀ = α 1 - α₀ := by rfl

@[simp, grind =]
theorem holonomyDisplacement_eq_zero_iff {J : ℕ} (α : ℝ → FiberVec J) (α₀ : FiberVec J) :
    holonomyDisplacement α α₀ = 0 ↔ α 1 = α₀ := by exact sub_eq_zero

/-! ### Universal Flatness: Score First Integral, Kernel Rank, and Curvature Vanishing -/

/-- The linear differential $ds : \mathbb{R}^K \times \mathbb{R}^J \toₗ[\mathbb{R}] \mathbb{R}^J$
of the fiber score at a point with observed information blocks $G_{BF}$ and $G_{FF}$, acting by
$(v_B, v_F) \mapsto -(G_{BF} v_B + G_{FF} v_F)$. -/
def scoreDifferentialLM {K J : ℕ} (G_BF : Matrix (Fin J) (Fin K) ℝ)
    (G_FF : Matrix (Fin J) (Fin J) ℝ) : TotalSpace K J →ₗ[ℝ] FiberVec J where
  toFun p := -(G_BF.mulVec p.1 + G_FF.mulVec p.2)
  map_add' p q := by
    change -(G_BF.mulVec (p.1 + q.1) + G_FF.mulVec (p.2 + q.2)) =
      -(G_BF.mulVec p.1 + G_FF.mulVec p.2) + -(G_BF.mulVec q.1 + G_FF.mulVec q.2)
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    ext j; simp only [Pi.neg_apply, Pi.add_apply]; ring
  map_smul' c p := by
    change -(G_BF.mulVec (c • p.1) + G_FF.mulVec (c • p.2)) =
      c • -(G_BF.mulVec p.1 + G_FF.mulVec p.2)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, smul_neg]

@[simp, grind =]
theorem scoreDifferentialLM_apply {K J : ℕ} (G_BF : Matrix (Fin J) (Fin K) ℝ)
    (G_FF : Matrix (Fin J) (Fin J) ℝ) (p : TotalSpace K J) :
    scoreDifferentialLM G_BF G_FF p = -(G_BF.mulVec p.1 + G_FF.mulVec p.2) := by rfl

private theorem pi_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private theorem fderiv_uncurry_inl {K J : ℕ}
    (s : BaseVec K → FiberVec J → FiberVec J) (θ : BaseVec K) (α : FiberVec J)
    {ds : TotalSpace K J →L[ℝ] FiberVec J}
    (hds : HasFDerivAt (fun p : TotalSpace K J ↦ s p.1 p.2) ds (θ, α)) (j : Fin J)
    (v : BaseVec K) : fderiv ℝ (fun θ' : BaseVec K ↦ s θ' α j) θ v = ds (v, 0) j := by
  have hinl : HasFDerivAt (fun θ' : BaseVec K ↦ (θ', α))
      (ContinuousLinearMap.inl ℝ (BaseVec K) (FiberVec J)) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const α θ)
  have hθ := HasFDerivAt.comp θ (hasFDerivAt_pi'.mp hds j) hinl
  change fderiv ℝ ((fun p : TotalSpace K J ↦ s p.1 p.2 j) ∘ fun θ' : BaseVec K ↦ (θ', α)) θ v =
    ds (v, 0) j
  rw [hθ.fderiv]; simp [ContinuousLinearMap.proj_apply]

private theorem fderiv_uncurry_inr {K J : ℕ}
    (s : BaseVec K → FiberVec J → FiberVec J) (θ : BaseVec K) (α : FiberVec J)
    {ds : TotalSpace K J →L[ℝ] FiberVec J}
    (hds : HasFDerivAt (fun p : TotalSpace K J ↦ s p.1 p.2) ds (θ, α)) (j : Fin J)
    (w : FiberVec J) : fderiv ℝ (fun α' : FiberVec J ↦ s θ α' j) α w = ds (0, w) j := by
  have hinr : HasFDerivAt (fun α' : FiberVec J ↦ (θ, α'))
      (ContinuousLinearMap.inr ℝ (BaseVec K) (FiberVec J)) α :=
    (hasFDerivAt_const θ α).prodMk (hasFDerivAt_id α)
  have hα := HasFDerivAt.comp α (hasFDerivAt_pi'.mp hds j) hinr
  change fderiv ℝ ((fun p : TotalSpace K J ↦ s p.1 p.2 j) ∘ fun α' : FiberVec J ↦ (θ, α')) α w =
    ds (0, w) j
  rw [hα.fderiv]; simp [ContinuousLinearMap.proj_apply]

/-- When the fiber score $s(\theta, \alpha) = \partial_\alpha \ell(\theta, \alpha)$ is
Fréchet-differentiable at $(\theta, \alpha)$, its total derivative coincides with
`scoreDifferentialLM` built from `observedGBF ℓ θ α` and `observedGFF ℓ θ α`. -/
theorem hasFDerivAt_fiberScore_eq_scoreDifferentialLM {K J : ℕ}
    (ℓ : BaseVec K → FiberVec J → ℝ) (θ : BaseVec K) (α : FiberVec J)
    {ds : TotalSpace K J →L[ℝ] FiberVec J}
    (hds : HasFDerivAt (fun p : TotalSpace K J ↦ fiberScore ℓ p.1 p.2) ds (θ, α))
    (p : TotalSpace K J) :
    ds p = scoreDifferentialLM (observedGBF ℓ θ α) (observedGFF ℓ θ α) p := by
  ext j
  have hGBF : ∀ k : Fin K, observedGBF ℓ θ α j k = -ds (Pi.single k 1, 0) j := fun k ↦ by
    rw [observedGBF_apply, fderiv_uncurry_inl (fiberScore ℓ) θ α hds j]
  have hGFF : ∀ l : Fin J, observedGFF ℓ θ α j l = -ds (0, Pi.single l 1) j := fun l ↦ by
    rw [observedGFF_apply, fderiv_uncurry_inr (fiberScore ℓ) θ α hds j]
  have hp : p = ContinuousLinearMap.inl ℝ (BaseVec K) (FiberVec J) p.1 +
      ContinuousLinearMap.inr ℝ (BaseVec K) (FiberVec J) p.2 := by ext k <;> simp
  have hds_p : ds p j = (∑ k : Fin K, p.1 k * ds (Pi.single k 1, 0) j) +
      (∑ l : Fin J, p.2 l * ds (0, Pi.single l 1) j) := by
    conv_lhs => rw [hp, pi_eq_sum_single p.1, pi_eq_sum_single p.2]
    rw [map_sum, map_sum, map_add, map_sum, map_sum]
    simp only [map_smul, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hds_p]
  simp only [scoreDifferentialLM_apply, Pi.neg_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    hGBF, hGFF, neg_mul, Finset.sum_neg_distrib]
  have h1 : (∑ k : Fin K, p.1 k * ds (Pi.single k 1, 0) j) =
      ∑ k : Fin K, ds (Pi.single k 1, 0) j * p.1 k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : (∑ l : Fin J, p.2 l * ds (0, Pi.single l 1) j) =
      ∑ l : Fin J, ds (0, Pi.single l 1) j * p.2 l :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [h1, h2]; ring

/-- The score differential vanishes identically along every horizontal lift
$(v_B, A v_B)$ when $G_{FF}$ is nonsingular:
$(-G_{FF})(A v_B) + (-G_{BF}) v_B = 0$. -/
theorem scoreDifferential_horizontalLift_eq_zero {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    (-G_FF).mulVec ((ehresmannConnection G_FF G_BF).mulVec v_B) + (-G_BF).mulVec v_B = 0 := by
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, mulVec_ehresmannConnection hG, neg_neg, add_neg_cancel]

theorem scoreDifferentialLM_horizontalLift_eq_zero {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) (v_B : BaseVec K) :
    scoreDifferentialLM G_BF G_FF (horizontalLift (ehresmannConnection G_FF G_BF) v_B) = 0 := by
  simp only [scoreDifferentialLM_apply, horizontalLift_fst, horizontalLift_snd,
    mulVec_ehresmannConnection hG, add_neg_cancel, neg_zero]

/-- When $G_{FF}$ is nonsingular, a tangent vector $p = (v_B, v_F)$ belongs to the kernel of the
score differential if and only if $v_F = A v_B$. -/
theorem mem_ker_scoreDifferentialLM_iff {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) (p : TotalSpace K J) :
    p ∈ LinearMap.ker (scoreDifferentialLM G_BF G_FF) ↔
      p.2 = (ehresmannConnection G_FF G_BF).mulVec p.1 := by
  rw [LinearMap.mem_ker, scoreDifferentialLM_apply, neg_eq_zero,
    eq_ehresmannConnection_mulVec_iff hG]

/-- When $G_{FF}$ is nonsingular, the kernel of the score differential coincides with the
horizontal subspace (the range of the horizontal lift map). -/
theorem ker_scoreDifferential_eq_horizontalSubspace {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) :
    LinearMap.ker (scoreDifferentialLM G_BF G_FF) =
      LinearMap.range (horizontalLiftLM (ehresmannConnection G_FF G_BF)) := by
  ext p
  rw [mem_ker_scoreDifferentialLM_iff hG, LinearMap.mem_range]
  exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩

/-- Linear isomorphism between the base tangent space $\mathbb{R}^K$ and the horizontal subspace
$\mathrm{im}(\mathrm{horizontalLiftLM}\,A) \subseteq \mathbb{R}^K \times \mathbb{R}^J$. -/
noncomputable def horizontalSubspaceEquiv {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) :
    BaseVec K ≃ₗ[ℝ] LinearMap.range (horizontalLiftLM A) :=
  LinearEquiv.ofInjective (horizontalLiftLM A) (horizontalLiftLM_injective A)

/-- The horizontal distribution has dimension $K$. -/
theorem finrank_horizontalSubspace_eq {K J : ℕ} (A : Matrix (Fin J) (Fin K) ℝ) :
    Module.finrank ℝ (LinearMap.range (horizontalLiftLM A)) = K := by
  rw [← (horizontalSubspaceEquiv A).finrank_eq, Module.finrank_fin_fun]

/-- When $G_{FF}$ is nonsingular, $\ker ds$ has dimension $K$, matching the rank of the horizontal
distribution. -/
theorem finrank_ker_scoreDifferentialLM_eq {K J : ℕ} {G_FF : Matrix (Fin J) (Fin J) ℝ}
    (hG : IsUnit G_FF.det) (G_BF : Matrix (Fin J) (Fin K) ℝ) :
    Module.finrank ℝ (LinearMap.ker (scoreDifferentialLM G_BF G_FF)) = K := by
  rw [ker_scoreDifferential_eq_horizontalSubspace hG, finrank_horizontalSubspace_eq]

/-- Along any parallel transport curve $(\gamma(t), \alpha(t))$ of the metric-orthogonal Ehresmann
connection $A = -G_{FF}^{-1} G_{BF}$ on $[0, 1]$ where $G_{FF}$ is nonsingular, the time derivative
of the fiber score $s(\gamma(t), \alpha(t))$ vanishes identically. -/
theorem hasDerivAt_score_along_transport_eq_zero {K J : ℕ} (s : TotalSpace K J → FiberVec J)
    (G_FF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin J) ℝ)
    (G_BF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (ds : ℝ → TotalSpace K J →L[ℝ] FiberVec J)
    (γ : ℝ → BaseVec K) (α : ℝ → FiberVec J) (α₀ : FiberVec J)
    (hTransport : IsParallelTransport
      (fun θ α' ↦ ehresmannConnection (G_FF θ α') (G_BF θ α')) γ α α₀)
    (hDet : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (G_FF (γ t) (α t)).det)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin K,
      HasDerivAt (fun τ ↦ γ τ k) (deriv (fun τ ↦ γ τ k) t) t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt s (ds t) (γ t, α t))
    (hds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : TotalSpace K J,
      ds t p = scoreDifferentialLM (G_BF (γ t) (α t)) (G_FF (γ t) (α t)) p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ s (γ τ, α τ)) 0 t := by
  have hcurve : HasDerivAt (fun τ ↦ (γ τ, α τ))
      (horizontalLift (ehresmannConnection (G_FF (γ t) (α t)) (G_BF (γ t) (α t)))
        (fun k ↦ deriv (fun τ ↦ γ τ k) t)) t :=
    (hasDerivAt_pi.mpr (hγ t ht)).prodMk (hasDerivAt_pi.mpr (hTransport.2 t ht))
  have hcomp := (hs t ht).comp_hasDerivAt t hcurve
  rwa [hds t ht, scoreDifferentialLM_horizontalLift_eq_zero (hDet t ht)] at hcomp

/-- The fiber score $s(\gamma(t), \alpha(t))$ is a vector first integral (constant in $t$) along
any parallel transport path of the metric-orthogonal Ehresmann connection on $[0, 1]$. -/
theorem score_eq_of_isParallelTransport {K J : ℕ} (s : TotalSpace K J → FiberVec J)
    (G_FF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin J) ℝ)
    (G_BF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (ds : ℝ → TotalSpace K J →L[ℝ] FiberVec J)
    (γ : ℝ → BaseVec K) (α : ℝ → FiberVec J) (α₀ : FiberVec J)
    (hTransport : IsParallelTransport
      (fun θ α' ↦ ehresmannConnection (G_FF θ α') (G_BF θ α')) γ α α₀)
    (hDet : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (G_FF (γ t) (α t)).det)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin K,
      HasDerivAt (fun τ ↦ γ τ k) (deriv (fun τ ↦ γ τ k) t) t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt s (ds t) (γ t, α t))
    (hds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : TotalSpace K J,
      ds t p = scoreDifferentialLM (G_BF (γ t) (α t)) (G_FF (γ t) (α t)) p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s (γ t, α t) = s (γ 0, α₀) := by
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u ↦ s (γ u, α u)) 0 τ :=
    fun τ hτ ↦ hasDerivAt_score_along_transport_eq_zero s G_FF G_BF ds γ α α₀
      hTransport hDet hγ hs hds hτ
  rw [← hTransport.1]
  exact constant_of_has_deriv_right_zero
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) t ht

/-- Around any closed base loop ($\gamma(1) = \gamma(0)$), parallel transport under the
metric-orthogonal Ehresmann connection preserves the conditional fiber score
$s(\gamma(0), \alpha(1)) = s(\gamma(0), \alpha_0)$, and wherever the conditional score
$\alpha' \mapsto s(\gamma(0), \alpha')$ is injective on the fiber, the holonomy displacement
vanishes identically ($\Delta \alpha = 0$). -/
theorem holonomyDisplacement_eq_zero_of_flat {K J : ℕ} (s : TotalSpace K J → FiberVec J)
    (G_FF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin J) ℝ)
    (G_BF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (ds : ℝ → TotalSpace K J →L[ℝ] FiberVec J)
    (γ : ℝ → BaseVec K) (α : ℝ → FiberVec J) (α₀ : FiberVec J)
    (hTransport : IsParallelTransport
      (fun θ α' ↦ ehresmannConnection (G_FF θ α') (G_BF θ α')) γ α α₀)
    (hDet : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (G_FF (γ t) (α t)).det)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin K,
      HasDerivAt (fun τ ↦ γ τ k) (deriv (fun τ ↦ γ τ k) t) t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt s (ds t) (γ t, α t))
    (hds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : TotalSpace K J,
      ds t p = scoreDifferentialLM (G_BF (γ t) (α t)) (G_FF (γ t) (α t)) p)
    (hLoop : γ 1 = γ 0) (hInj : Function.Injective (fun α' : FiberVec J ↦ s (γ 0, α'))) :
    holonomyDisplacement α α₀ = 0 := by
  have hscore := score_eq_of_isParallelTransport s G_FF G_BF ds γ α α₀
    hTransport hDet hγ hs hds ⟨zero_le_one, le_rfl⟩
  rw [hLoop] at hscore
  exact holonomyDisplacement_eq_zero_iff α α₀ |>.mpr (hInj hscore)

/-- The flat trivialisation map $\Phi(\theta, \alpha) = (\theta, s(\theta, \alpha))$ replacing the
fiber coordinate by the conditional score vector. -/
def flatTrivialisation {K J : ℕ} (s : BaseVec K → FiberVec J → FiberVec J)
    (p : TotalSpace K J) : TotalSpace K J := (p.1, s p.1 p.2)

theorem flatTrivialisation_def {K J : ℕ} (s : BaseVec K → FiberVec J → FiberVec J)
    (p : TotalSpace K J) : flatTrivialisation s p = (p.1, s p.1 p.2) := by rfl

theorem bundleProj_flatTrivialisation {K J : ℕ} (s : BaseVec K → FiberVec J → FiberVec J)
    (p : TotalSpace K J) : bundleProj (flatTrivialisation s p) = bundleProj p := by rfl

/-- The flat trivialisation $(\theta, \alpha) \mapsto (\theta, s(\theta, \alpha))$ is globally
injective whenever each fiber score map $\alpha \mapsto s(\theta, \alpha)$ is injective. -/
theorem flatTrivialisation_injective {K J : ℕ} {s : BaseVec K → FiberVec J → FiberVec J}
    (hInj : ∀ θ : BaseVec K, Function.Injective (s θ)) :
    Function.Injective (flatTrivialisation s) := by
  intro p q h
  unfold flatTrivialisation at h
  rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
  rw [h1] at h2
  exact Prod.ext h1 (hInj q.1 h2)

/-- The flat trivialisation $(\theta, \alpha) \mapsto (\theta, s(\theta, \alpha))$ is globally
bijective whenever each fiber score map $\alpha \mapsto s(\theta, \alpha)$ is bijective. -/
theorem flatTrivialisation_bijective {K J : ℕ} {s : BaseVec K → FiberVec J → FiberVec J}
    (hBij : ∀ θ : BaseVec K, Function.Bijective (s θ)) :
    Function.Bijective (flatTrivialisation s) := by
  refine ⟨flatTrivialisation_injective (fun θ ↦ (hBij θ).1), fun q ↦ ?_⟩
  obtain ⟨α, hα⟩ := (hBij q.1).2 q.2
  exact ⟨(q.1, α), Prod.ext rfl hα⟩

/-- Under the flat trivialisation $\Phi(\theta, \alpha) = (\theta, s(\theta, \alpha))$, the
pushforward of any horizontal lift $(v_B, A v_B)$ has zero fiber component:
$d\Phi(v_B, A v_B) = (v_B, 0)$. -/
theorem fderiv_flatTrivialisation_horizontalLift {K J : ℕ}
    (s : BaseVec K → FiberVec J → FiberVec J)
    (G_FF : Matrix (Fin J) (Fin J) ℝ) (G_BF : Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α : FiberVec J) {ds : TotalSpace K J →L[ℝ] FiberVec J}
    (hs : HasFDerivAt (fun p : TotalSpace K J ↦ s p.1 p.2) ds (θ, α))
    (hds : ∀ p : TotalSpace K J, ds p = scoreDifferentialLM G_BF G_FF p)
    (hDet : IsUnit G_FF.det) (v_B : BaseVec K) :
    fderiv ℝ (flatTrivialisation s) (θ, α)
      (horizontalLift (ehresmannConnection G_FF G_BF) v_B) = (v_B, 0) := by
  have hPhi : HasFDerivAt (flatTrivialisation s)
      ((ContinuousLinearMap.fst ℝ (BaseVec K) (FiberVec J)).prod ds) (θ, α) :=
    (ContinuousLinearMap.fst ℝ (BaseVec K) (FiberVec J)).hasFDerivAt.prodMk hs
  rw [hPhi.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    horizontalLift_fst, hds, scoreDifferentialLM_horizontalLift_eq_zero hDet]

/-- The $(j, a, b)$-component of the full Ehresmann curvature tensor of a connection field
$A : \mathbb{R}^K \to \mathbb{R}^J \to \mathbb{R}^{J \times K}$ at $(\theta, \alpha)$:
$$R_{j, a, b} = \partial_{\theta_a} A_{j, b} - \partial_{\theta_b} A_{j, a}
  + \sum_{l=1}^J \left(A_{l, a} \partial_{\alpha_l} A_{j, b}
    - A_{l, b} \partial_{\alpha_l} A_{j, a}\right).$$ -/
noncomputable def fullEhresmannCurvature {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j : Fin J) (a b : Fin K) : ℝ :=
  fderiv ℝ (fun θ' ↦ A θ' α j b) θ (Pi.single a 1) -
    fderiv ℝ (fun θ' ↦ A θ' α j a) θ (Pi.single b 1) +
    ∑ l : Fin J,
      (A θ α l a * fderiv ℝ (fun α' ↦ A θ α' j b) α (Pi.single l 1) -
        A θ α l b * fderiv ℝ (fun α' ↦ A θ α' j a) α (Pi.single l 1))

theorem fullEhresmannCurvature_def {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j : Fin J) (a b : Fin K) :
    fullEhresmannCurvature A θ α j a b =
      fderiv ℝ (fun θ' ↦ A θ' α j b) θ (Pi.single a 1) -
        fderiv ℝ (fun θ' ↦ A θ' α j a) θ (Pi.single b 1) +
        ∑ l : Fin J,
          (A θ α l a * fderiv ℝ (fun α' ↦ A θ α' j b) α (Pi.single l 1) -
            A θ α l b * fderiv ℝ (fun α' ↦ A θ α' j a) α (Pi.single l 1)) := by rfl

/-- The full Ehresmann curvature tensor is antisymmetric in the base indices $(a, b)$. -/
theorem fullEhresmannCurvature_antisymm {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α : FiberVec J) (j : Fin J) (a b : Fin K) :
    fullEhresmannCurvature A θ α j a b = -fullEhresmannCurvature A θ α j b a := by
  unfold fullEhresmannCurvature
  have hsum :
      (∑ l : Fin J,
        (A θ α l a * fderiv ℝ (fun α' ↦ A θ α' j b) α (Pi.single l 1) -
          A θ α l b * fderiv ℝ (fun α' ↦ A θ α' j a) α (Pi.single l 1))) =
      -(∑ l : Fin J,
        (A θ α l b * fderiv ℝ (fun α' ↦ A θ α' j a) α (Pi.single l 1) -
          A θ α l a * fderiv ℝ (fun α' ↦ A θ α' j b) α (Pi.single l 1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]; ring

/-- The full Ehresmann curvature tensor of the metric-orthogonal connection
$A = -G_{FF}^{-1} G_{BF}$ vanishes identically whenever $G_{FF}(\theta, \alpha)$ is nonsingular and
the partial derivatives of $G_{FF}$ and $G_{BF}$ satisfy the Hessian mixed-partial symmetry
relations of a smooth log-posterior. -/
theorem fullEhresmannCurvature_eq_zero {K J : ℕ}
    (G_FF : BaseVec K → FiberVec J → Matrix (Fin J) (Fin J) ℝ)
    (G_BF A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α : FiberVec J) (hDet : IsUnit (G_FF θ α).det)
    (hRel : ∀ θ' α', G_FF θ' α' * A θ' α' = -G_BF θ' α')
    (hDiffθ_GFF : ∀ m r : Fin J, DifferentiableAt ℝ (fun θ' ↦ G_FF θ' α m r) θ)
    (hDiffθ_A : ∀ r : Fin J, ∀ c : Fin K, DifferentiableAt ℝ (fun θ' ↦ A θ' α r c) θ)
    (hDiffα_GFF : ∀ m r : Fin J, DifferentiableAt ℝ (fun α' ↦ G_FF θ α' m r) α)
    (hDiffα_A : ∀ r : Fin J, ∀ c : Fin K, DifferentiableAt ℝ (fun α' ↦ A θ α' r c) α)
    (hSymm_BB : ∀ m : Fin J, ∀ a b : Fin K,
      fderiv ℝ (fun θ' ↦ G_BF θ' α m b) θ (Pi.single a 1) =
        fderiv ℝ (fun θ' ↦ G_BF θ' α m a) θ (Pi.single b 1))
    (hSymm_BF : ∀ m l : Fin J, ∀ c : Fin K,
      fderiv ℝ (fun α' ↦ G_BF θ α' m c) α (Pi.single l 1) =
        fderiv ℝ (fun θ' ↦ G_FF θ' α m l) θ (Pi.single c 1))
    (hSymm_FF : ∀ m l r : Fin J,
      fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) =
        fderiv ℝ (fun α' ↦ G_FF θ α' m l) α (Pi.single r 1))
    (j : Fin J) (a b : Fin K) :
    fullEhresmannCurvature A θ α j a b = 0 := by
  have hProdθ : ∀ (m : Fin J) (d c : Fin K),
      ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun θ' ↦ A θ' α r c) θ (Pi.single d 1) =
        -fderiv ℝ (fun θ' ↦ G_BF θ' α m c) θ (Pi.single d 1) -
          ∑ r : Fin J, fderiv ℝ (fun θ' ↦ G_FF θ' α m r) θ (Pi.single d 1) * A θ α r c := by
    intro m d c
    have hfun : (fun θ' ↦ G_BF θ' α m c) =
        fun θ' ↦ -∑ r : Fin J, G_FF θ' α m r * A θ' α r c := by
      ext θ'
      have hentry := congr_fun (congr_fun (hRel θ' α) m) c
      simp only [Matrix.mul_apply, Matrix.neg_apply] at hentry; linarith
    have hneg_fderiv :
        HasFDerivAt (fun θ' ↦ G_BF θ' α m c)
          (-(∑ r : Fin J,
            (G_FF θ α m r • fderiv ℝ (fun θ' ↦ A θ' α r c) θ +
              A θ α r c • fderiv ℝ (fun θ' ↦ G_FF θ' α m r) θ))) θ := by
      rw [hfun]
      exact (HasFDerivAt.fun_sum fun r _ ↦
        (hDiffθ_GFF m r).hasFDerivAt.mul (hDiffθ_A r c).hasFDerivAt).neg
    have heval := congr_arg (fun L : BaseVec K →L[ℝ] ℝ ↦ L (Pi.single d 1)) hneg_fderiv.fderiv
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib] at heval
    have hcomm :
        (∑ r : Fin J, A θ α r c * fderiv ℝ (fun θ' ↦ G_FF θ' α m r) θ (Pi.single d 1)) =
          ∑ r : Fin J, fderiv ℝ (fun θ' ↦ G_FF θ' α m r) θ (Pi.single d 1) * A θ α r c :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  have hProdα : ∀ (m l : Fin J) (c : Fin K),
      ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun α' ↦ A θ α' r c) α (Pi.single l 1) =
        -fderiv ℝ (fun α' ↦ G_BF θ α' m c) α (Pi.single l 1) -
          ∑ r : Fin J, fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r c := by
    intro m l c
    have hfun : (fun α' ↦ G_BF θ α' m c) =
        fun α' ↦ -∑ r : Fin J, G_FF θ α' m r * A θ α' r c := by
      ext α'
      have hentry := congr_fun (congr_fun (hRel θ α') m) c
      simp only [Matrix.mul_apply, Matrix.neg_apply] at hentry; linarith
    have hneg_fderiv :
        HasFDerivAt (fun α' ↦ G_BF θ α' m c)
          (-(∑ r : Fin J,
            (G_FF θ α m r • fderiv ℝ (fun α' ↦ A θ α' r c) α +
              A θ α r c • fderiv ℝ (fun α' ↦ G_FF θ α' m r) α))) α := by
      rw [hfun]
      exact (HasFDerivAt.fun_sum fun r _ ↦
        (hDiffα_GFF m r).hasFDerivAt.mul (hDiffα_A r c).hasFDerivAt).neg
    have heval := congr_arg (fun L : FiberVec J →L[ℝ] ℝ ↦ L (Pi.single l 1)) hneg_fderiv.fderiv
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib] at heval
    have hcomm :
        (∑ r : Fin J, A θ α r c * fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1)) =
          ∑ r : Fin J, fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r c :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  have hMulZero : (G_FF θ α).mulVec (fun r ↦ fullEhresmannCurvature A θ α r a b) = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, fullEhresmannCurvature, Pi.zero_apply]
    have hExpand :
        (∑ r : Fin J, G_FF θ α m r *
          (fderiv ℝ (fun θ' ↦ A θ' α r b) θ (Pi.single a 1) -
            fderiv ℝ (fun θ' ↦ A θ' α r a) θ (Pi.single b 1) +
            ∑ l : Fin J,
              (A θ α l a * fderiv ℝ (fun α' ↦ A θ α' r b) α (Pi.single l 1) -
                A θ α l b * fderiv ℝ (fun α' ↦ A θ α' r a) α (Pi.single l 1)))) =
          (∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun θ' ↦ A θ' α r b) θ (Pi.single a 1)) -
            (∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun θ' ↦ A θ' α r a) θ (Pi.single b 1)) +
            (∑ l : Fin J, A θ α l a *
              ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun α' ↦ A θ α' r b) α (Pi.single l 1)) -
            (∑ l : Fin J, A θ α l b *
              ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun α' ↦ A θ α' r a) α (Pi.single l 1)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r l ↦ G_FF θ α m r *
          (A θ α l a * fderiv ℝ (fun α' ↦ A θ α' r b) α (Pi.single l 1)))]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r l ↦ G_FF θ α m r *
          (A θ α l b * fderiv ℝ (fun α' ↦ A θ α' r a) α (Pi.single l 1)))]
      have h1 : (∑ x : Fin J, ∑ y : Fin J,
          G_FF θ α m y * (A θ α x a * fderiv ℝ (fun α' ↦ A θ α' y b) α (Pi.single x 1))) =
          ∑ x : Fin J, ∑ y : Fin J,
            A θ α x a * (G_FF θ α m y * fderiv ℝ (fun α' ↦ A θ α' y b) α (Pi.single x 1)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      have h2 : (∑ x : Fin J, ∑ y : Fin J,
          G_FF θ α m y * (A θ α x b * fderiv ℝ (fun α' ↦ A θ α' y a) α (Pi.single x 1))) =
          ∑ x : Fin J, ∑ y : Fin J,
            A θ α x b * (G_FF θ α m y * fderiv ℝ (fun α' ↦ A θ α' y a) α (Pi.single x 1)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h1, h2]; ring
    rw [hExpand, hProdθ m a b, hProdθ m b a]
    have hSum1 :
        (∑ l : Fin J, A θ α l a *
          ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun α' ↦ A θ α' r b) α (Pi.single l 1)) =
        -(∑ l : Fin J, fderiv ℝ (fun θ' ↦ G_FF θ' α m l) θ (Pi.single b 1) * A θ α l a) -
          ∑ l : Fin J, ∑ r : Fin J,
            A θ α l a * fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r b := by
      trans ∑ l : Fin J, A θ α l a *
        (-fderiv ℝ (fun α' ↦ G_BF θ α' m b) α (Pi.single l 1) -
          ∑ r : Fin J, fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r b)
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [hProdα m l b]
      · simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hSymm_BF m l b, mul_comm]
        · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hSum2 :
        (∑ l : Fin J, A θ α l b *
          ∑ r : Fin J, G_FF θ α m r * fderiv ℝ (fun α' ↦ A θ α' r a) α (Pi.single l 1)) =
        -(∑ l : Fin J, fderiv ℝ (fun θ' ↦ G_FF θ' α m l) θ (Pi.single a 1) * A θ α l b) -
          ∑ l : Fin J, ∑ r : Fin J,
            A θ α l a * fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r b := by
      trans ∑ l : Fin J, A θ α l b *
        (-fderiv ℝ (fun α' ↦ G_BF θ α' m a) α (Pi.single l 1) -
          ∑ r : Fin J, fderiv ℝ (fun α' ↦ G_FF θ α' m r) α (Pi.single l 1) * A θ α r a)
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [hProdα m l a]
      · simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hSymm_BF m l a, mul_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hSymm_FF m r l]; ring
    rw [hSum1, hSum2, hSymm_BB m a b]; ring
  have hInv := congr_arg (G_FF θ α)⁻¹.mulVec hMulZero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (G_FF θ α) hDet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hInv
  exact congr_fun hInv j

/-! ### Linearised Curvature and Stokes Area Prediction -/

/-- The fiber-frozen (linearised) connection $\tilde{A}(\theta) = A(\theta, \alpha_0)$ evaluated at
a fixed reference fiber vector $\alpha_0 \in \mathbb{R}^J$. -/
def linearisedConnection {K J : ℕ} (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) : Matrix (Fin J) (Fin K) ℝ := A θ α₀

theorem linearisedConnection_def {K J : ℕ} (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) : linearisedConnection A α₀ θ = A θ α₀ := by rfl

@[simp, grind =]
theorem linearisedConnection_apply {K J : ℕ} (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) (j : Fin J) (k : Fin K) :
    linearisedConnection A α₀ θ j k = A θ α₀ j k := by rfl

/-- The exterior-derivative curvature tensor of the fiber-frozen connection
$\tilde{A}(\theta) = A(\theta, \alpha_0)$:
$F_{j, a, b}(\theta, \alpha_0) = \partial_{\theta_a} A_{j, b}(\theta, \alpha_0)
  - \partial_{\theta_b} A_{j, a}(\theta, \alpha_0)$. -/
noncomputable def linearisedCurvature {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) (j : Fin J) (a b : Fin K) : ℝ :=
  fderiv ℝ (fun θ' ↦ linearisedConnection A α₀ θ' j b) θ (Pi.single a 1) -
    fderiv ℝ (fun θ' ↦ linearisedConnection A α₀ θ' j a) θ (Pi.single b 1)

theorem linearisedCurvature_def {K J : ℕ} (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) (j : Fin J) (a b : Fin K) :
    linearisedCurvature A α₀ θ j a b =
      fderiv ℝ (fun θ' ↦ linearisedConnection A α₀ θ' j b) θ (Pi.single a 1) -
        fderiv ℝ (fun θ' ↦ linearisedConnection A α₀ θ' j a) θ (Pi.single b 1) := by rfl

theorem linearisedCurvature_antisymm {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (α₀ : FiberVec J) (θ : BaseVec K) (j : Fin J) (a b : Fin K) :
    linearisedCurvature A α₀ θ j a b = -linearisedCurvature A α₀ θ j b a := by
  exact (neg_sub _ _).symm

/-- The full Ehresmann curvature decomposes into the fiber-frozen linearised curvature plus the
vertical commutator correction $\sum_l (A_{l, a} \partial_{\alpha_l} A_{j, b} -
A_{l, b} \partial_{\alpha_l} A_{j, a})$. -/
theorem fullEhresmannCurvature_eq_linearisedCurvature_add_vertical {K J : ℕ}
    (A : BaseVec K → FiberVec J → Matrix (Fin J) (Fin K) ℝ)
    (θ : BaseVec K) (α₀ : FiberVec J) (j : Fin J) (a b : Fin K) :
    fullEhresmannCurvature A θ α₀ j a b =
      linearisedCurvature A α₀ θ j a b +
        ∑ l : Fin J,
          (A θ α₀ l a * fderiv ℝ (fun α' ↦ A θ α' j b) α₀ (Pi.single l 1) -
            A θ α₀ l b * fderiv ℝ (fun α' ↦ A θ α' j a) α₀ (Pi.single l 1)) := by rfl

/-- Scalar linearised curvature $F_j = \partial_{\theta_1} A_{j, 2} - \partial_{\theta_2} A_{j, 1}$
on a two-dimensional base $(\theta_1, \theta_2) \in \mathbb{R}^2$. -/
noncomputable def linearisedCurvature2D (A₁ A₂ : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  deriv (fun u ↦ A₂ u θ₂) θ₁ - deriv (fun v ↦ A₁ θ₁ v) θ₂

theorem linearisedCurvature2D_def (A₁ A₂ : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    linearisedCurvature2D A₁ A₂ θ₁ θ₂ =
      deriv (fun u ↦ A₂ u θ₂) θ₁ - deriv (fun v ↦ A₁ θ₁ v) θ₂ := by rfl

/-- Leading-order Stokes area prediction $\Delta \alpha_j \approx F_j \cdot \mathcal{A}$ for the
holonomy of the fiber-frozen connection around a small loop of enclosed area $\mathcal{A}$. -/
def stokesHolonomyPrediction (F_j area : ℝ) : ℝ := F_j * area

theorem stokesHolonomyPrediction_def (F_j area : ℝ) :
    stokesHolonomyPrediction F_j area = F_j * area := by rfl

@[simp, grind =]
theorem stokesHolonomyPrediction_zero_curvature (area : ℝ) :
    stokesHolonomyPrediction 0 area = 0 := by exact zero_mul area

@[simp, grind =]
theorem stokesHolonomyPrediction_zero_area (F_j : ℝ) :
    stokesHolonomyPrediction F_j 0 = 0 := by exact mul_zero F_j

/-! ### Loop-Conditional Dependence Diagnostic -/

/-- A pair of chain iteration indices $(s, e)$ is a detected base-space loop pair with minimum gap
$g$ and tolerance $\varepsilon$ if $e - s \ge g$ and $\|\theta_e - \theta_s\|_2 < \varepsilon$. -/
def IsLoopPair {K : ℕ} (θ : ℕ → BaseVec K) (g : ℕ) (ε : ℝ) (s e : ℕ) : Prop :=
  s + g ≤ e ∧ Real.sqrt (∑ k : Fin K, (θ e k - θ s k) ^ 2) < ε

theorem isLoopPair_def {K : ℕ} (θ : ℕ → BaseVec K) (g : ℕ) (ε : ℝ) (s e : ℕ) :
    IsLoopPair θ g ε s e =
      (s + g ≤ e ∧ Real.sqrt (∑ k : Fin K, (θ e k - θ s k) ^ 2) < ε) := by rfl

@[simp, grind =]
theorem isLoopPair_iff {K : ℕ} (θ : ℕ → BaseVec K) (g : ℕ) (ε : ℝ) (s e : ℕ) :
    IsLoopPair θ g ε s e ↔
      s + g ≤ e ∧ Real.sqrt (∑ k : Fin K, (θ e k - θ s k) ^ 2) < ε := by rfl

/-- Exponential loop-tightness weight $w(d, \bar{d}) = \exp(-d / \bar{d})$ assigning larger weight
to tighter approximate base-space loops. -/
noncomputable def loopTightnessWeight (d d_bar : ℝ) : ℝ := Real.exp (-d / d_bar)

theorem loopTightnessWeight_def (d d_bar : ℝ) :
    loopTightnessWeight d d_bar = Real.exp (-d / d_bar) := by rfl

@[simp, grind =]
theorem loopTightnessWeight_zero (d_bar : ℝ) : loopTightnessWeight 0 d_bar = 1 := by
  simp [loopTightnessWeight]

theorem loopTightnessWeight_pos (d d_bar : ℝ) : 0 < loopTightnessWeight d d_bar := by
  exact Real.exp_pos (-d / d_bar)

theorem loopTightnessWeight_le_of_le {d₁ d₂ d_bar : ℝ} (hbar : 0 < d_bar) (hd : d₁ ≤ d₂) :
    loopTightnessWeight d₂ d_bar ≤ loopTightnessWeight d₁ d_bar :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hd) hbar.le)

/-- Ridge-regularized weighted sum of squares $\sum_{k=1}^M w_k \alpha_{s_k, j}^2 + \delta$ in the
denominator of the loop-conditional dependence estimator. -/
def wlsDependenceDenom {M : ℕ} (w α_s : Fin M → ℝ) (δ : ℝ) : ℝ :=
  (∑ k : Fin M, w k * (α_s k) ^ 2) + δ

theorem wlsDependenceDenom_def {M : ℕ} (w α_s : Fin M → ℝ) (δ : ℝ) :
    wlsDependenceDenom w α_s δ = (∑ k : Fin M, w k * (α_s k) ^ 2) + δ := by rfl

/-- The ridge-regularized weighted least squares denominator is strictly positive whenever all loop
weights are non-negative and the ridge penalty $\delta$ is positive. -/
theorem wlsDependenceDenom_pos {M : ℕ} {w : Fin M → ℝ} (hw : ∀ k : Fin M, 0 ≤ w k)
    (α_s : Fin M → ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < wlsDependenceDenom w α_s δ := by
  unfold wlsDependenceDenom
  have hsum : 0 ≤ ∑ k : Fin M, w k * (α_s k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg (α_s k))
  linarith

/-- Per-group ridge-regularized weighted least squares loop-conditional dependence estimator
$$\hat{\rho}_j = \frac{\sum_{k=1}^M w_k \alpha_{e_k, j} \alpha_{s_k, j}}
  {\sum_{k=1}^M w_k \alpha_{s_k, j}^2 + \delta}.$$ -/
noncomputable def wlsDependenceCoeff {M : ℕ} (w α_s α_e : Fin M → ℝ) (δ : ℝ) : ℝ :=
  (∑ k : Fin M, w k * α_e k * α_s k) / ((∑ k : Fin M, w k * (α_s k) ^ 2) + δ)

theorem wlsDependenceCoeff_def {M : ℕ} (w α_s α_e : Fin M → ℝ) (δ : ℝ) :
    wlsDependenceCoeff w α_s α_e δ =
      (∑ k : Fin M, w k * α_e k * α_s k) / ((∑ k : Fin M, w k * (α_s k) ^ 2) + δ) := by rfl

@[simp, grind =]
theorem wlsDependenceCoeff_zero_right {M : ℕ} (w α_s : Fin M → ℝ) (δ : ℝ) :
    wlsDependenceCoeff w α_s 0 δ = 0 := by simp [wlsDependenceCoeff]

@[simp, grind =]
theorem wlsDependenceCoeff_zero_left {M : ℕ} (w α_e : Fin M → ℝ) (δ : ℝ) :
    wlsDependenceCoeff w 0 α_e δ = 0 := by simp [wlsDependenceCoeff]

theorem wlsDependenceCoeff_smul_right {M : ℕ} (w α_s α_e : Fin M → ℝ) (c δ : ℝ) :
    wlsDependenceCoeff w α_s (c • α_e) δ = c * wlsDependenceCoeff w α_s α_e δ := by
  have hsum : (∑ k : Fin M, w k * (c • α_e) k * α_s k) =
      c * ∑ k : Fin M, w k * α_e k * α_s k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [wlsDependenceCoeff, wlsDependenceCoeff, hsum, mul_div_assoc]

/-- In the unregularized ($\delta = 0$) full-persistence limit $\alpha_e = \alpha_s$ with nonzero
weighted energy, $\hat{\rho}_j = 1$. -/
theorem wlsDependenceCoeff_self_zero_ridge {M : ℕ} (w α_s : Fin M → ℝ)
    (hS : (∑ k : Fin M, w k * (α_s k) ^ 2) ≠ 0) : wlsDependenceCoeff w α_s α_s 0 = 1 := by
  unfold wlsDependenceCoeff
  rw [add_zero]
  have hnum : (∑ k : Fin M, w k * α_s k * α_s k) = ∑ k : Fin M, w k * (α_s k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum, div_self hS]

/-- In the ridge-regularized ($\delta > 0$) full-persistence regime $\alpha_e = \alpha_s$ with
strictly positive weighted energy, $\hat{\rho}_j \in (0, 1)$. -/
theorem wlsDependenceCoeff_self_bounds {M : ℕ} (w α_s : Fin M → ℝ) {δ : ℝ}
    (hS : 0 < ∑ k : Fin M, w k * (α_s k) ^ 2) (hδ : 0 < δ) :
    0 < wlsDependenceCoeff w α_s α_s δ ∧ wlsDependenceCoeff w α_s α_s δ < 1 := by
  unfold wlsDependenceCoeff
  have hnum : (∑ k : Fin M, w k * α_s k * α_s k) = ∑ k : Fin M, w k * (α_s k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum]
  have hden : 0 < (∑ k : Fin M, w k * (α_s k) ^ 2) + δ := by linarith
  exact ⟨div_pos hS hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Diagonal transport matrix estimator $\hat{P} = \mathrm{diag}(\hat{\rho}_1, \ldots,
\hat{\rho}_J) \in \mathbb{R}^{J \times J}$. -/
def diagTransportMatrix {J : ℕ} (ρ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ := Matrix.diagonal ρ

theorem diagTransportMatrix_def {J : ℕ} (ρ : Fin J → ℝ) :
    diagTransportMatrix ρ = Matrix.diagonal ρ := by rfl

@[simp, grind =]
theorem diagTransportMatrix_apply_same {J : ℕ} (ρ : Fin J → ℝ) (j : Fin J) :
    diagTransportMatrix ρ j j = ρ j := by exact Matrix.diagonal_apply_eq ρ j

/-- Mean loop-conditional dependence coefficient $\bar{\rho} = J^{-1} \sum_{j=1}^J \hat{\rho}_j$. -/
noncomputable def meanDependenceCoeff {J : ℕ} (ρ : Fin J → ℝ) : ℝ :=
  (∑ j : Fin J, ρ j) / (J : ℝ)

theorem meanDependenceCoeff_def {J : ℕ} (ρ : Fin J → ℝ) :
    meanDependenceCoeff ρ = (∑ j : Fin J, ρ j) / (J : ℝ) := by rfl

@[simp, grind =]
theorem meanDependenceCoeff_zero {J : ℕ} : meanDependenceCoeff (0 : Fin J → ℝ) = 0 := by
  simp [meanDependenceCoeff]

theorem meanDependenceCoeff_const {J : ℕ} (hJ : 0 < J) (c : ℝ) :
    meanDependenceCoeff (fun _ : Fin J ↦ c) = c := by
  unfold meanDependenceCoeff
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hJ.ne')

/-- Squared Frobenius deviation $\|\hat{P} - I\|_F^2 = \sum_{j=1}^J (\hat{\rho}_j - 1)^2$ of the
diagonal transport estimator from the identity matrix. -/
def frobeniusDeviationSq {J : ℕ} (ρ : Fin J → ℝ) : ℝ := ∑ j : Fin J, (ρ j - 1) ^ 2

theorem frobeniusDeviationSq_def {J : ℕ} (ρ : Fin J → ℝ) :
    frobeniusDeviationSq ρ = ∑ j : Fin J, (ρ j - 1) ^ 2 := by rfl

theorem frobeniusDeviationSq_nonneg {J : ℕ} (ρ : Fin J → ℝ) : 0 ≤ frobeniusDeviationSq ρ :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (ρ j - 1)

/-- Frobenius deviation $\|\hat{P} - I\|_F = \sqrt{\sum_{j=1}^J (\hat{\rho}_j - 1)^2}$ of the
diagonal transport estimator from the identity matrix. -/
noncomputable def frobeniusDeviation {J : ℕ} (ρ : Fin J → ℝ) : ℝ :=
  Real.sqrt (frobeniusDeviationSq ρ)

theorem frobeniusDeviation_def {J : ℕ} (ρ : Fin J → ℝ) :
    frobeniusDeviation ρ = Real.sqrt (frobeniusDeviationSq ρ) := by rfl

/-- At the zero transport limit $\hat{P} = 0$ (independent loop endpoints), the Frobenius deviation
from the identity equals $\sqrt{J}$. -/
@[simp]
theorem frobeniusDeviation_zero {J : ℕ} :
    frobeniusDeviation (0 : Fin J → ℝ) = Real.sqrt (J : ℝ) := by
  simp [frobeniusDeviation, frobeniusDeviationSq]

/-- At the identity transport limit $\hat{P} = I$ ($\hat{\rho}_j = 1$ for all $j$), the Frobenius
deviation from the identity vanishes. -/
@[simp]
theorem frobeniusDeviation_one {J : ℕ} :
    frobeniusDeviation (fun _ : Fin J ↦ (1 : ℝ)) = 0 := by
  simp [frobeniusDeviation, frobeniusDeviationSq]

/-- At $\hat{\rho}_j = 2$, the Frobenius deviation from the identity also equals $\sqrt{J}$,
demonstrating its symmetry around $\hat{\rho}_j = 1$. -/
theorem frobeniusDeviation_two {J : ℕ} :
    frobeniusDeviation (fun _ : Fin J ↦ (2 : ℝ)) = Real.sqrt (J : ℝ) := by
  unfold frobeniusDeviation frobeniusDeviationSq
  have h1 : (2 : ℝ) - 1 = 1 := by ring
  simp [h1]

end Papers.arxiv_2606_19655
