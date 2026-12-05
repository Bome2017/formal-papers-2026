module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Discrete-Gradient Subdifferential Models and Goldstein Consistency

Formalization under standard Lean axioms of the nonsmooth stationarity, Goldstein
subdifferential, and discrete-gradient approximation foundations of Morteza Kimiaei, Saman
Babaie-Kafaki, and Zohre Aminifard, *"An Approximate Conjugate Subgradient Algorithm with Matrix
Parameter for Derivative-Free Nonsmooth Optimization Problems"*, `arXiv:2606.29084v1`.

## Main declarations

- `IsClarkeStationary`, `diffPoints`, `measure_compl_diffPoints_eq_zero`,
  `clarkeGradSet_eq_convexHull_seq_limits`, `IsEpsClarkeStationary`,
  `exists_norm_le_on_isBounded_clarkeGradSet`.
- `goldsteinSubdiff_eq_convexHull_clarkeGradBall`, `IsModelGoldsteinStationary`,
  `isModelGoldsteinStationary_of_dg_covering`,
  `tendsto_infDist_model_of_asymptotic_consistency`,
  `tendsto_infDist_goldsteinSubdiff_of_asymptotic_consistency`.
- `unitDirections`, `IsMaxAbsCoord`, `maxAbsCoord`, `one_div_sqrt_le_abs_of_isMaxAbsCoord`,
  `hypercubeVertices`, `posInfinitesimals`, `dgOffsetVec`, `dgEvalPoint`, `discreteGradient`,
  `sub_eq_mul_inner_discreteGradient`.
- `discreteGradientSetParam`, `discreteGradientSetAll`, `dgLipschitzConst`,
  `norm_discreteGradient_le_mul_lipschitz`, `descent_of_minNorm_discreteGradientSetParam`,
  `zero_mem_discreteGradientSetParam_of_isLocalMin`, `goldsteinDGSetParam`, `goldsteinDGSetAll`,
  `initialLevelSet`, `isCompact_initialLevelSet_of_locallyLipschitz`, `IsClarkeDGConsistent`,
  `IsClarkeDGConsistentAll`, `isClarkeDGConsistent_of_contDiff`, `smoothHypotFun`,
  `isBounded_initialLevelSet_smoothHypotFun`, `isClarkeDGConsistent_smoothHypotFun`,
  `not_isClarkeDGConsistentAll_smoothHypotFun`,
  `convexHull_sampledDG_subset_goldsteinSubdiff_add_closedBall`,
  `convexHull_subset_goldsteinSubdiff_add_totalError`,
  `infDist_zero_goldsteinSubdiff_le_add_error`, `isClarkeStationary_of_tendsto_dg_model`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):
- Sections 2.1--2.2 (`\label{subsec:problem_setting}`, `\label{subsec:stationarity}`,
  `\label{eq:clarke}`, `\label{eq:clarkesub}`) and Remark 3 (`\label{rem:clarke_properties}`).
- Section 2.3 (`\label{subsec:goldstein_stationarity}`, `\label{prop:DG_to_Goldstein}`,
  `\label{rem:asymptotic_consistency}`).
- Section 2.4 (`\label{subsec:discrete_gradient}`, `\label{e.imax}`, `\label{eq:xgrad_alg}`,
  `\label{eq:zlambda}`).
- Sections 2.5 and 2.7 (`\label{subsec:dg_sets}`, `\label{subsec:approx_descent}`,
  `\label{prop:Vk_consistency}`, `\label{eq:Vk_goldstein_bar}`,
  `\label{eq:dg_stationarity_residual}`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2606_29084

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section DimensionParam

variable {n : ℕ}

/-! ### Private Bridges and Norm Helpers -/

private lemma toDual_eq_innerSL (v : Euc n) :
    InnerProductSpace.toDual ℝ (Euc n) v = innerSL ℝ v := by ext; rfl

private lemma clarkeGradSet_eq_clarkeGradSubdiff (f : Euc n → ℝ) (x : Euc n) :
    NonsmoothOptimization.clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext v
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    toDual_eq_innerSL]

private lemma isLocallyLipschitzAt_of_locallyLipschitz {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    (x : Euc n) : VariationalAnalysis.IsLocallyLipschitzAt f x :=
  VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x

private lemma clarkeGradSet_eq_toDual_symm_clarkeJacobian {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) (x : Euc n) :
    NonsmoothOptimization.clarkeGradSet f x =
      (InnerProductSpace.toDual ℝ (Euc n)).symm '' VariationalAnalysis.clarkeJacobian f x := by
  rw [NonsmoothOptimization.clarkeGradSet_def,
    VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
      (isLocallyLipschitzAt_of_locallyLipschitz hf x)]

private lemma abs_coord_le_norm (v : Euc n) (j : Fin n) : |v j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma norm_euclideanSingle_one (j : Fin n) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one j

private lemma norm_le_sqrt_mul_of_forall_abs_le {v : Euc n} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : Fin n, |v j| ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin n, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = (n : ℝ) * B ^ 2 := by simp
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma closedBall_add_closedBall_subset {E : Type*} [SeminormedAddCommGroup E]
    (r₁ r₂ : ℝ) :
    Metric.closedBall (0 : E) r₁ + Metric.closedBall (0 : E) r₂ ⊆
      Metric.closedBall (0 : E) (r₁ + r₂) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
  exact (norm_add_le a b).trans (add_le_add ha hb)

/-! ### Clarke Stationarity, Rademacher Gradient Hull, and Subdifferential Regularity -/

/-- Clarke stationarity of `x` for `f : EuclideanSpace ℝ (Fin n) → ℝ`, defined by
`0 ∈ clarkeGradSet f x`. -/
def IsClarkeStationary (f : Euc n → ℝ) (x : Euc n) : Prop :=
  (0 : Euc n) ∈ NonsmoothOptimization.clarkeGradSet f x
/-- Definitional unfolding of `IsClarkeStationary`. -/
theorem isClarkeStationary_def (f : Euc n → ℝ) (x : Euc n) :
    IsClarkeStationary f x = ((0 : Euc n) ∈ NonsmoothOptimization.clarkeGradSet f x) := by rfl
/-- Logical characterization of `IsClarkeStationary`. -/
@[simp, grind =] theorem isClarkeStationary_iff {f : Euc n → ℝ} {x : Euc n} :
    IsClarkeStationary f x ↔ (0 : Euc n) ∈ NonsmoothOptimization.clarkeGradSet f x := by rfl

/-- Directional-derivative characterization of Clarke stationarity: `0 ∈ clarkeGradSet f x`
holds if and only if `0 ≤ clarkeDirDeriv f x d` for every direction `d`. -/
theorem isClarkeStationary_iff_forall_clarkeDirDeriv_nonneg {f : Euc n → ℝ} {x : Euc n} :
    IsClarkeStationary f x ↔ ∀ d, 0 ≤ VariationalAnalysis.clarkeDirDeriv f x d := by
  rw [isClarkeStationary_iff, NonsmoothOptimization.mem_clarkeGradSet_iff_forall_inner_le]
  exact forall_congr' fun _ ↦ by simp

/-- Real-valued directional-derivative characterization of Clarke stationarity for locally
Lipschitz functions. -/
theorem isClarkeStationary_iff_forall_toReal_clarkeDirDeriv_nonneg {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x : Euc n} :
    IsClarkeStationary f x ↔ ∀ d, 0 ≤ (VariationalAnalysis.clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_of_locallyLipschitz hf x
  rw [isClarkeStationary_iff_forall_clarkeDirDeriv_nonneg]
  refine forall_congr' fun d ↦ ?_
  have hd_coe := hK.coe_toReal_clarkeDirDeriv d
  rw [← hd_coe]; exact EReal.coe_nonneg

/-- Every local minimizer of `f` is a Clarke stationary point. -/
theorem isClarkeStationary_of_isLocalMin {f : Euc n → ℝ} {x : Euc n} (hmin : IsLocalMin f x) :
    IsClarkeStationary f x := by
  rw [isClarkeStationary_iff, clarkeGradSet_eq_clarkeGradSubdiff]
  exact VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hmin

/-- The set of Fréchet differentiability points of `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def diffPoints (f : Euc n → ℝ) : Set (Euc n) := {x | DifferentiableAt ℝ f x}
/-- Definitional unfolding of `diffPoints`. -/
theorem diffPoints_def (f : Euc n → ℝ) : diffPoints f = {x | DifferentiableAt ℝ f x} := by rfl
/-- Membership characterization of `diffPoints`. -/
@[simp, grind =] theorem mem_diffPoints_iff {f : Euc n → ℝ} {x : Euc n} :
    x ∈ diffPoints f ↔ DifferentiableAt ℝ f x := by rfl

/-- By Rademacher's theorem, the complement of `diffPoints f` has Lebesgue measure zero for any
locally Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem measure_compl_diffPoints_eq_zero {f : Euc n → ℝ} (hf : LocallyLipschitz f) :
    MeasureTheory.volume (diffPoints f)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : Measure (Euc n)), x ∈ diffPoints f := by
    filter_upwards [(hf.locallyLipschitzOn (s := Set.univ)).ae_differentiableAt_of_mem
      isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  rwa [MeasureTheory.ae_iff] at hae

/-- Rademacher gradient-hull representation of the Clarke subdifferential of a locally Lipschitz
function on `EuclideanSpace ℝ (Fin n)` as the convex hull of sequential limits of gradients at
differentiability points. -/
theorem clarkeGradSet_eq_convexHull_seq_limits {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    (x : Euc n) :
    NonsmoothOptimization.clarkeGradSet f x =
      convexHull ℝ {g | ∃ u : ℕ → Euc n,
        (∀ k, u k ∈ diffPoints f) ∧ Filter.Tendsto u Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun k ↦ gradient f (u k)) Filter.atTop (nhds g)} := by
  let φ := (InnerProductSpace.toDual ℝ (Euc n)).symm
  rw [clarkeGradSet_eq_toDual_symm_clarkeJacobian hf x, VariationalAnalysis.clarkeJacobian_def,
    show (⇑φ '' convexHull ℝ (VariationalAnalysis.bouligandJacobian f x)) =
      convexHull ℝ (⇑φ '' VariationalAnalysis.bouligandJacobian f x) from
      φ.toLinearEquiv.image_convexHull _]
  congr 1; ext g
  simp only [Set.mem_image, VariationalAnalysis.mem_bouligandJacobian_iff, Set.mem_ofPred_eq,
    mem_diffPoints_iff]
  refine ⟨fun ⟨M, ⟨u, hux, hud, huf⟩, hMg⟩ ↦ ⟨u, hud, hux, hMg ▸ (φ.continuous.tendsto M).comp huf⟩,
    fun ⟨u, hud, hux, hug⟩ ↦ ⟨φ.symm g, ⟨u, hux, hud, ?_⟩, φ.apply_symm_apply g⟩⟩
  exact ((φ.symm.continuous.tendsto g).comp hug).congr fun k ↦
    φ.symm_apply_apply (fderiv ℝ f (u k))

/-- Nonemptiness of `clarkeGradSet f x` for locally Lipschitz `f`. -/
theorem nonempty_clarkeGradSet {f : Euc n → ℝ} (hf : LocallyLipschitz f) (x : Euc n) :
    (NonsmoothOptimization.clarkeGradSet f x).Nonempty :=
  NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (isLocallyLipschitzAt_of_locallyLipschitz hf x)

/-- Compactness of `clarkeGradSet f x` for locally Lipschitz `f` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_clarkeGradSet {f : Euc n → ℝ} (hf : LocallyLipschitz f) (x : Euc n) :
    IsCompact (NonsmoothOptimization.clarkeGradSet f x) := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_of_locallyLipschitz hf x
  rw [clarkeGradSet_eq_clarkeGradSubdiff]; exact hK.isCompact_clarkeGradSubdiff

/-- Sequential outer semicontinuity (closed graph) of `clarkeGradSet f` for locally Lipschitz `f`.
-/
theorem mem_clarkeGradSet_of_tendsto {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {u g : ℕ → Euc n} {x g₀ : Euc n} (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hmem : ∀ k, g k ∈ NonsmoothOptimization.clarkeGradSet f (u k))
    (hg : Filter.Tendsto g Filter.atTop (nhds g₀)) :
    g₀ ∈ NonsmoothOptimization.clarkeGradSet f x := by
  rw [clarkeGradSet_eq_clarkeGradSubdiff]
  exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
    (isLocallyLipschitzAt_of_locallyLipschitz hf x) hu hg
    (.of_forall fun k ↦ clarkeGradSet_eq_clarkeGradSubdiff f (u k) ▸ hmem k)

/-- Uniform norm boundedness of `clarkeGradSet f` over any bounded set `C` when `f` is locally
Lipschitz. -/
theorem exists_norm_le_on_isBounded_clarkeGradSet {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {C : Set (Euc n)} (hC : Bornology.IsBounded C) :
    ∃ M > 0, ∀ x ∈ C, ∀ g ∈ NonsmoothOptimization.clarkeGradSet f x, ‖g‖ ≤ M := by
  have hKcpt : IsCompact (⋃ z ∈ closure C, VariationalAnalysis.clarkeJacobian f z) :=
    VariationalAnalysis.isCompact_biUnion_clarkeJacobian hC.isCompact_closure fun z _ ↦ hf z
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hKcpt.isBounded
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x hx g hg ↦ ?_⟩
  rw [clarkeGradSet_eq_toDual_symm_clarkeJacobian hf x] at hg
  rcases hg with ⟨M, hM, rfl⟩
  have hMb : M ∈ Metric.closedBall 0 R := hR (Set.mem_biUnion (subset_closure hx) hM)
  rw [Metric.mem_closedBall, dist_zero_right] at hMb
  exact ((InnerProductSpace.toDual ℝ (Euc n)).symm.norm_map M).trans_le
    (hMb.trans (le_max_left R 1))

/-- `ε`-Clarke stationarity of `x` for `f`, requiring an element `v ∈ clarkeGradSet f x` with
`‖v‖ ≤ ε`. -/
def IsEpsClarkeStationary (f : Euc n → ℝ) (ε : ℝ) (x : Euc n) : Prop :=
  ∃ v ∈ NonsmoothOptimization.clarkeGradSet f x, ‖v‖ ≤ ε
/-- Definitional unfolding of `IsEpsClarkeStationary`. -/
theorem isEpsClarkeStationary_def (f : Euc n → ℝ) (ε : ℝ) (x : Euc n) :
    IsEpsClarkeStationary f ε x = (∃ v ∈ NonsmoothOptimization.clarkeGradSet f x, ‖v‖ ≤ ε) := by rfl
/-- Logical characterization of `IsEpsClarkeStationary`. -/
@[simp, grind =] theorem isEpsClarkeStationary_iff {f : Euc n → ℝ} {ε : ℝ} {x : Euc n} :
    IsEpsClarkeStationary f ε x ↔ ∃ v ∈ NonsmoothOptimization.clarkeGradSet f x, ‖v‖ ≤ ε := by rfl

/-- For locally Lipschitz `f`, `IsEpsClarkeStationary f ε x` is equivalent to
`Metric.infDist 0 (clarkeGradSet f x) ≤ ε`. -/
theorem isEpsClarkeStationary_iff_infDist_le {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {ε : ℝ} {x : Euc n} :
    IsEpsClarkeStationary f ε x ↔
      Metric.infDist 0 (NonsmoothOptimization.clarkeGradSet f x) ≤ ε := by
  refine ⟨fun ⟨v, hv, hvn⟩ ↦ (Metric.infDist_le_dist_of_mem hv).trans
    (by simpa [dist_zero_left] using hvn), fun hinf ↦ ?_⟩
  obtain ⟨v, hv⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
    (nonempty_clarkeGradSet hf x) (NonsmoothOptimization.isClosed_clarkeGradSet f x) 0
  obtain ⟨hv_mem, hv_dist⟩ := VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hv
  rw [dist_zero_left] at hv_dist; exact ⟨v, hv_mem, hv_dist.le.trans hinf⟩

/-! ### Goldstein Subdifferential and Approximate Stationarity Consistency -/

private lemma isCompact_clarkeGradBall {f : Euc n → ℝ} (hf : LocallyLipschitz f) (ε : ℝ)
    (x : Euc n) : IsCompact (NonsmoothOptimization.clarkeGradBall f ε x) := by
  let φ := (InnerProductSpace.toDual ℝ (Euc n)).symm
  have heq : NonsmoothOptimization.clarkeGradBall f ε x =
      ⇑φ '' (⋃ z ∈ Metric.closedBall x ε, VariationalAnalysis.clarkeJacobian f z) := by
    ext g
    simp only [NonsmoothOptimization.mem_clarkeGradBall_iff, Set.mem_image, Set.mem_iUnion,
      exists_prop]
    refine ⟨fun ⟨y, hy, hg⟩ ↦ ?_, fun ⟨M, ⟨y, hy, hM⟩, hMg⟩ ↦ ?_⟩
    · rw [clarkeGradSet_eq_toDual_symm_clarkeJacobian hf y] at hg
      rcases hg with ⟨M, hM, rfl⟩; exact ⟨M, ⟨y, hy, hM⟩, rfl⟩
    · refine ⟨y, hy, ?_⟩
      rw [clarkeGradSet_eq_toDual_symm_clarkeJacobian hf y]; exact ⟨M, hM, hMg⟩
  rw [heq]
  exact (VariationalAnalysis.isCompact_biUnion_clarkeJacobian (isCompact_closedBall x ε)
    fun z _ ↦ hf z).image φ.continuous

/-- For locally Lipschitz `f` and `0 ≤ ε`, `goldsteinSubdiff f ε x` is nonempty. -/
theorem nonempty_goldsteinSubdiff {f : Euc n → ℝ} (hf : LocallyLipschitz f) {ε : ℝ}
    (hε : 0 ≤ ε) (x : Euc n) : (NonsmoothOptimization.goldsteinSubdiff f ε x).Nonempty := by
  obtain ⟨g, hg⟩ := nonempty_clarkeGradSet hf x
  exact ⟨g, NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f ε x
    (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨x, Metric.mem_closedBall_self hε, hg⟩)⟩

/-- Convexity of `goldsteinSubdiff f ε x`. -/
theorem convex_goldsteinSubdiff (f : Euc n → ℝ) (ε : ℝ) (x : Euc n) :
    Convex ℝ (NonsmoothOptimization.goldsteinSubdiff f ε x) := by
  rw [NonsmoothOptimization.goldsteinSubdiff_def]; exact (convex_convexHull ℝ _).closure

/-- In finite dimensions, `clarkeGradBall f ε x` is compact for locally Lipschitz `f`, so its
convex hull is already closed and `goldsteinSubdiff f ε x = convexHull ℝ (clarkeGradBall f ε x)`. -/
theorem goldsteinSubdiff_eq_convexHull_clarkeGradBall {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    (ε : ℝ) (x : Euc n) :
    NonsmoothOptimization.goldsteinSubdiff f ε x =
      convexHull ℝ (NonsmoothOptimization.clarkeGradBall f ε x) := by
  rw [NonsmoothOptimization.goldsteinSubdiff_def]
  exact (isCompact_clarkeGradBall hf ε x).convexHull.isClosed.closure_eq

/-- Compactness of `goldsteinSubdiff f ε x` for locally Lipschitz `f` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_goldsteinSubdiff {f : Euc n → ℝ} (hf : LocallyLipschitz f) (ε : ℝ)
    (x : Euc n) : IsCompact (NonsmoothOptimization.goldsteinSubdiff f ε x) := by
  rw [goldsteinSubdiff_eq_convexHull_clarkeGradBall hf ε x]
  exact (isCompact_clarkeGradBall hf ε x).convexHull

/-- Approximate Goldstein stationarity relative to a model set `S`: there exists `v` in
`convexHull ℝ S` with `‖v‖ ≤ δ`. -/
def IsModelGoldsteinStationary (δ : ℝ) (S : Set (Euc n)) : Prop := ∃ v ∈ convexHull ℝ S, ‖v‖ ≤ δ
/-- Definitional unfolding of `IsModelGoldsteinStationary`. -/
theorem isModelGoldsteinStationary_def (δ : ℝ) (S : Set (Euc n)) :
    IsModelGoldsteinStationary δ S = (∃ v ∈ convexHull ℝ S, ‖v‖ ≤ δ) := by rfl
/-- Logical characterization of `IsModelGoldsteinStationary`. -/
@[simp, grind =] theorem isModelGoldsteinStationary_iff {δ : ℝ} {S : Set (Euc n)} :
    IsModelGoldsteinStationary δ S ↔ ∃ v ∈ convexHull ℝ S, ‖v‖ ≤ δ := by rfl

/-- For a finite model `S : Finset (EuclideanSpace ℝ (Fin n))`, `IsModelGoldsteinStationary δ S`
is equivalent to `S.Nonempty ∧ Metric.infDist 0 (convexHull ℝ S) ≤ δ`. -/
theorem isModelGoldsteinStationary_finset_iff_infDist_le {δ : ℝ} {S : Finset (Euc n)} :
    IsModelGoldsteinStationary δ (S : Set (Euc n)) ↔
      S.Nonempty ∧ Metric.infDist 0 (convexHull ℝ (S : Set (Euc n))) ≤ δ := by
  refine ⟨fun ⟨v, hv, hvn⟩ ↦ ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨v, hv⟩),
      (Metric.infDist_le_dist_of_mem hv).trans (by simpa [dist_zero_left] using hvn)⟩,
    fun ⟨hne, hinf⟩ ↦ ?_⟩
  have hcpt : IsCompact (convexHull ℝ (S : Set (Euc n))) := S.finite_toSet.isCompact.convexHull
  obtain ⟨v, hv⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed
    (Finset.coe_nonempty.2 hne).convexHull hcpt.isClosed 0
  obtain ⟨hv_mem, hv_dist⟩ := VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hv
  rw [dist_zero_left] at hv_dist; exact ⟨v, hv_mem, hv_dist.le.trans hinf⟩

private lemma exists_norm_le_of_subset_add_closedBall {A B : Set (Euc n)} {δ r : ℝ}
    (hsub : A ⊆ B + Metric.closedBall 0 r) (hA : ∃ v ∈ A, ‖v‖ ≤ δ) :
    ∃ w ∈ B, ‖w‖ ≤ δ + r := by
  rcases hA with ⟨v, hvA, hv_norm⟩; rcases hsub hvA with ⟨w, hwB, e, he, hwe⟩
  rw [Metric.mem_closedBall, dist_zero_right] at he
  exact ⟨w, hwB, (eq_sub_of_add_eq hwe).symm ▸ (norm_sub_le v e).trans (add_le_add hv_norm he)⟩

/-- Consistency of discrete-gradient model stationarity with finite Goldstein covering models: if
`convexHull ℝ V ⊆ goldsteinSubdiff f ε x + closedBall 0 δk` and
`goldsteinSubdiff f ε x ⊆ convexHull ℝ G + closedBall 0 ηk`, then `(δ, V)`-stationarity implies
`(δ + δk + ηk, G)`-stationarity. -/
theorem isModelGoldsteinStationary_of_dg_covering {f : Euc n → ℝ} {ε δ δk ηk : ℝ} {x : Euc n}
    {V G : Finset (Euc n)}
    (hcovV : convexHull ℝ (V : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δk)
    (hcovG : NonsmoothOptimization.goldsteinSubdiff f ε x ⊆
      convexHull ℝ (G : Set (Euc n)) + Metric.closedBall 0 ηk)
    (hstat : IsModelGoldsteinStationary δ (V : Set (Euc n))) :
    IsModelGoldsteinStationary (δ + δk + ηk) (G : Set (Euc n)) :=
  exists_norm_le_of_subset_add_closedBall hcovG
    (exists_norm_le_of_subset_add_closedBall hcovV hstat)

/-- Asymptotic consistency for finite Goldstein models: vanishing model residuals and covering
errors imply `Metric.infDist 0 (convexHull ℝ (G k)) → 0`. -/
theorem tendsto_infDist_model_of_asymptotic_consistency {f : Euc n → ℝ} {ε : ℕ → ℝ}
    {x : ℕ → Euc n} {V G : ℕ → Set (Euc n)} {τ ρ η : ℕ → ℝ}
    (hcovV : ∀ k, convexHull ℝ (V k) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k) + Metric.closedBall 0 (ρ k))
    (hcovG : ∀ k, NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k) ⊆
      convexHull ℝ (G k) + Metric.closedBall 0 (η k))
    (hstat : ∀ k, IsModelGoldsteinStationary (τ k) (V k))
    (hτ : Filter.Tendsto τ Filter.atTop (nhds 0))
    (hρ : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hη : Filter.Tendsto η Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Metric.infDist 0 (convexHull ℝ (G k))) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
    (by simpa using (hτ.add hρ).add hη)
  obtain ⟨u, hu, hun⟩ := exists_norm_le_of_subset_add_closedBall (hcovG k)
    (exists_norm_le_of_subset_add_closedBall (hcovV k) (hstat k))
  exact (Metric.infDist_le_dist_of_mem hu).trans (by simpa [dist_zero_left] using hun)

/-- Asymptotic consistency with the true Goldstein subdifferential: vanishing discrete-gradient
stationarity residuals `τ k → 0` and model errors `ρ k → 0` imply
`Metric.infDist 0 (goldsteinSubdiff f (ε k) (x k)) → 0`. -/
theorem tendsto_infDist_goldsteinSubdiff_of_asymptotic_consistency {f : Euc n → ℝ} {ε : ℕ → ℝ}
    {x : ℕ → Euc n} {V : ℕ → Set (Euc n)} {τ ρ : ℕ → ℝ}
    (hcovV : ∀ k, convexHull ℝ (V k) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k) + Metric.closedBall 0 (ρ k))
    (hstat : ∀ k, IsModelGoldsteinStationary (τ k) (V k))
    (hτ : Filter.Tendsto τ Filter.atTop (nhds 0))
    (hρ : Filter.Tendsto ρ Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ Metric.infDist 0 (NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) (by simpa using hτ.add hρ)
  obtain ⟨w, hw, hwn⟩ := exists_norm_le_of_subset_add_closedBall (hcovV k) (hstat k)
  exact (Metric.infDist_le_dist_of_mem hw).trans (by simpa [dist_zero_left] using hwn)

end DimensionParam

/-! ### Discrete-Gradient Construction -/

/-- The unit sphere `D = {d ∈ ℝ^n | ‖d‖ = 1}` of sampling directions. -/
noncomputable def unitDirections (n : ℕ) : Set (Euc n) := Metric.sphere 0 1
/-- Definitional unfolding of `unitDirections`. -/
theorem unitDirections_def (n : ℕ) : unitDirections n = Metric.sphere 0 1 := by rfl
/-- Membership characterization of `unitDirections`. -/
@[simp, grind =] theorem mem_unitDirections_iff {n : ℕ} {d : Euc n} :
    d ∈ unitDirections n ↔ ‖d‖ = 1 := by simp [unitDirections_def]

/-- Predicate asserting that coordinate `i : Fin n` maximizes `|d j|` among all coordinates. -/
def IsMaxAbsCoord {n : ℕ} (d : Euc n) (i : Fin n) : Prop := ∀ j : Fin n, |d j| ≤ |d i|
/-- Definitional unfolding of `IsMaxAbsCoord`. -/
theorem isMaxAbsCoord_def {n : ℕ} (d : Euc n) (i : Fin n) :
    IsMaxAbsCoord d i = (∀ j : Fin n, |d j| ≤ |d i|) := by rfl
/-- Logical characterization of `IsMaxAbsCoord`. -/
@[simp, grind =] theorem isMaxAbsCoord_iff {n : ℕ} {d : Euc n} {i : Fin n} :
    IsMaxAbsCoord d i ↔ ∀ j : Fin n, |d j| ≤ |d i| := by rfl

/-- Canonical selector choosing a dominant coordinate `i ∈ argmax_j |d j|` for `[NeZero n]`. -/
noncomputable def maxAbsCoord {n : ℕ} [NeZero n] (d : Euc n) : Fin n :=
  (Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |d j|) Finset.univ_nonempty).choose

/-- `maxAbsCoord d` satisfies `IsMaxAbsCoord d (maxAbsCoord d)`. -/
theorem isMaxAbsCoord_maxAbsCoord {n : ℕ} [NeZero n] (d : Euc n) :
    IsMaxAbsCoord d (maxAbsCoord d) := fun j ↦
  (Finset.exists_max_image Finset.univ (fun m : Fin n ↦ |d m|) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- For any unit direction `d ∈ unitDirections n` and dominant coordinate `i`,
`1 / √n ≤ |d i|`. -/
theorem one_div_sqrt_le_abs_of_isMaxAbsCoord {n : ℕ} {d : Euc n} {i : Fin n}
    (hd : d ∈ unitDirections n) (hi : IsMaxAbsCoord d i) : 1 / Real.sqrt n ≤ |d i| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  have h1 : (1 : ℝ) ≤ (n : ℝ) * |d i| ^ 2 := by
    have hnorm : ‖d‖ ^ 2 = 1 := by rw [mem_unitDirections_iff.1 hd, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    calc (1 : ℝ) = ∑ j : Fin n, ‖d j‖ ^ 2 := hnorm.symm
      _ ≤ ∑ _j : Fin n, |d i| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi j) 2
      _ = (n : ℝ) * |d i| ^ 2 := by simp
  have hsq : (1 / Real.sqrt n) ^ 2 ≤ |d i| ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, div_le_iff₀ hn_pos, mul_comm]; exact h1
  exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2

/-- Any dominant coordinate `i` of a unit direction `d ∈ unitDirections n` satisfies `d i ≠ 0`. -/
theorem coord_ne_zero_of_isMaxAbsCoord {n : ℕ} {d : Euc n} {i : Fin n}
    (hd : d ∈ unitDirections n) (hi : IsMaxAbsCoord d i) : d i ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  exact abs_pos.1 <| (div_pos zero_lt_one (Real.sqrt_pos.2 hn_pos)).trans_le
    (one_div_sqrt_le_abs_of_isMaxAbsCoord hd hi)

/-- The set `G = {e ∈ ℝ^n | ∀ j, |e j| = 1}` of vertices of the `±1` hypercube. -/
def hypercubeVertices (n : ℕ) : Set (Euc n) := {e | ∀ j : Fin n, |e j| = 1}
/-- Definitional unfolding of `hypercubeVertices`. -/
theorem hypercubeVertices_def (n : ℕ) : hypercubeVertices n = {e | ∀ j : Fin n, |e j| = 1} := by
  rfl
/-- Membership characterization of `hypercubeVertices`. -/
@[simp, grind =] theorem mem_hypercubeVertices_iff {n : ℕ} {e : Euc n} :
    e ∈ hypercubeVertices n ↔ ∀ j : Fin n, |e j| = 1 := by rfl

/-- Every coordinate of a hypercube vertex `e ∈ hypercubeVertices n` is nonzero. -/
theorem coord_ne_zero_of_mem_hypercubeVertices {n : ℕ} {e : Euc n} (he : e ∈ hypercubeVertices n)
    (j : Fin n) : e j ≠ 0 := by
  intro h0; have h1 := he j; rw [h0, abs_zero] at h1; exact zero_ne_one h1

private def onesVertex (n : ℕ) : Euc n := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
@[simp] private lemma onesVertex_apply (n : ℕ) (j : Fin n) : onesVertex n j = 1 := rfl
private lemma onesVertex_mem_hypercubeVertices (n : ℕ) :
    onesVertex n ∈ hypercubeVertices n := fun _ ↦ by simp

/-- The class `P` of positive infinitesimal functions `z : ℝ → ℝ` satisfying `z(λ) > 0` for all
`λ > 0` and `z(λ) / λ → 0` as `λ → 0⁺`. -/
def posInfinitesimals : Set (ℝ → ℝ) :=
  {z | (∀ lam > 0, 0 < z lam) ∧
    Filter.Tendsto (fun lam ↦ z lam / lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)}
/-- Definitional unfolding of `posInfinitesimals`. -/
theorem posInfinitesimals_def :
    posInfinitesimals = {z | (∀ lam > 0, 0 < z lam) ∧
      Filter.Tendsto (fun lam ↦ z lam / lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)} := by rfl
/-- Membership characterization of `posInfinitesimals`. -/
@[simp, grind =] theorem mem_posInfinitesimals_iff {z : ℝ → ℝ} :
    z ∈ posInfinitesimals ↔ (∀ lam > 0, 0 < z lam) ∧
      Filter.Tendsto (fun lam ↦ z lam / lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Every `z ∈ posInfinitesimals` satisfies `z(λ) → 0` as `λ → 0⁺`. -/
theorem tendsto_zero_of_mem_posInfinitesimals {z : ℝ → ℝ} (hz : z ∈ posInfinitesimals) :
    Filter.Tendsto z (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hid : Filter.Tendsto (fun lam : ℝ ↦ lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul : Filter.Tendsto (fun lam : ℝ ↦ (z lam / lam) * lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using hz.2.mul hid
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact div_mul_cancel₀ (z lam) hlam.ne'

/-- The canonical quadratic perturbation `λ ↦ λ ^ 2` belongs to `posInfinitesimals`. -/
theorem sq_mem_posInfinitesimals : (fun lam : ℝ ↦ lam ^ 2) ∈ posInfinitesimals := by
  refine ⟨fun lam hlam ↦ sq_pos_of_pos hlam, ?_⟩
  have hid : Filter.Tendsto (fun lam : ℝ ↦ lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine hid.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [sq, mul_div_cancel_right₀ lam hlam.ne']

section DiscreteGradientCore

variable {n : ℕ}

/-- Partial geometric vertex-offset vector `e_k(ω) ∈ ℝ^n` (`k : Fin (n + 1)`), having `m`-th entry
`ω ^ (m + 1) * e_m` for `m < k` and `0` otherwise. -/
def dgOffsetVec (e : Euc n) (ω : ℝ) (k : Fin (n + 1)) : Euc n :=
  WithLp.toLp 2 fun m : Fin n ↦ if m.val < k.val then ω ^ (m.val + 1) * e m else 0
/-- Definitional unfolding of `dgOffsetVec`. -/
theorem dgOffsetVec_def (e : Euc n) (ω : ℝ) (k : Fin (n + 1)) :
    dgOffsetVec e ω k =
      WithLp.toLp 2 fun m : Fin n ↦ if m.val < k.val then ω ^ (m.val + 1) * e m else 0 := by rfl
/-- Coordinate formula for `dgOffsetVec`. -/
@[simp, grind =] theorem dgOffsetVec_apply (e : Euc n) (ω : ℝ) (k : Fin (n + 1)) (m : Fin n) :
    dgOffsetVec e ω k m = if m.val < k.val then ω ^ (m.val + 1) * e m else 0 := by rfl

/-- Auxiliary discrete-gradient evaluation point `x_k = (x + λ • d) + z(λ) • e_k(ω)` for
`k : Fin (n + 1)`. -/
def dgEvalPoint (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ) (k : Fin (n + 1)) : Euc n :=
  (x + lam • d) + z lam • dgOffsetVec e ω k
/-- Definitional unfolding of `dgEvalPoint`. -/
theorem dgEvalPoint_def (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ) (k : Fin (n + 1)) :
    dgEvalPoint x d e z lam ω k = (x + lam • d) + z lam • dgOffsetVec e ω k := by rfl
/-- At `k = 0`, `dgEvalPoint` equals `x + λ • d`. -/
@[simp, grind =] theorem dgEvalPoint_zero (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ) :
    dgEvalPoint x d e z lam ω 0 = x + lam • d := by ext m; simp [dgEvalPoint_def]

/-- Consecutive auxiliary evaluation points differ along the `j`-th coordinate axis by
`(z(λ) * ω ^ (j + 1) * e j) • single j 1`. -/
theorem dgEvalPoint_succ_sub_castSucc (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ) (j : Fin n) :
    dgEvalPoint x d e z lam ω j.succ - dgEvalPoint x d e z lam ω j.castSucc =
      (z lam * ω ^ (j.val + 1) * e j) • EuclideanSpace.single j (1 : ℝ) := by
  ext m
  simp only [dgEvalPoint_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dgOffsetVec_apply,
    Fin.val_succ, Fin.val_castSucc, smul_eq_mul, PiLp.single_apply]
  by_cases hmj : m = j
  · subst hmj; simp [mul_assoc]
  · have hval : m.val ≠ j.val := fun hv ↦ hmj (Fin.ext hv)
    have hlt_iff : (m.val < j.val + 1) ↔ (m.val < j.val) :=
      ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 h) hval, fun h ↦ Nat.lt_succ_of_lt h⟩
    simp [hmj, hlt_iff]

/-- Bagirov's discrete gradient `g_i(x, d, e, z, λ, ω) ∈ ℝ^n` associated with pivot coordinate
`i : Fin n`. -/
noncomputable def discreteGradient (f : Euc n → ℝ) (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ)
    (i : Fin n) : Euc n :=
  let offCoord (j : Fin n) : ℝ :=
    (f (dgEvalPoint x d e z lam ω j.succ) - f (dgEvalPoint x d e z lam ω j.castSucc)) /
      (z lam * ω ^ (j.val + 1) * e j)
  WithLp.toLp 2 fun j : Fin n ↦
    if j = i then
      (f (x + lam • d) - f x - lam * ∑ m ∈ Finset.univ.erase i, offCoord m * d m) / (lam * d i)
    else offCoord j
/-- Definitional unfolding of `discreteGradient`. -/
theorem discreteGradient_def (f : Euc n → ℝ) (x d e : Euc n) (z : ℝ → ℝ) (lam ω : ℝ)
    (i : Fin n) :
    discreteGradient f x d e z lam ω i =
      let offCoord (j : Fin n) : ℝ :=
        (f (dgEvalPoint x d e z lam ω j.succ) - f (dgEvalPoint x d e z lam ω j.castSucc)) /
          (z lam * ω ^ (j.val + 1) * e j)
      WithLp.toLp 2 fun j : Fin n ↦
        if j = i then
          (f (x + lam • d) - f x - lam * ∑ m ∈ Finset.univ.erase i, offCoord m * d m) / (lam * d i)
        else offCoord j := by rfl

/-- Off-pivot coordinate formula for `discreteGradient` (`j ≠ i`). -/
@[simp] theorem discreteGradient_apply_of_ne (f : Euc n → ℝ) (x d e : Euc n) (z : ℝ → ℝ)
    (lam ω : ℝ) {i j : Fin n} (hji : j ≠ i) :
    discreteGradient f x d e z lam ω i j =
      (f (dgEvalPoint x d e z lam ω j.succ) - f (dgEvalPoint x d e z lam ω j.castSucc)) /
        (z lam * ω ^ (j.val + 1) * e j) := by simp [discreteGradient_def, hji]

/-- Pivot coordinate formula for `discreteGradient` at `i`. -/
theorem discreteGradient_apply_self (f : Euc n → ℝ) (x d e : Euc n) (z : ℝ → ℝ)
    (lam ω : ℝ) (i : Fin n) :
    discreteGradient f x d e z lam ω i i =
      (f (x + lam • d) - f x -
        lam * ∑ m ∈ Finset.univ.erase i, discreteGradient f x d e z lam ω i m * d m) /
        (lam * d i) := by
  change (if i = i then _ else _) = _; simp only [↓reduceIte]; congr 3
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [discreteGradient_apply_of_ne f x d e z lam ω (Finset.ne_of_mem_erase hm)]

/-- Exact directional secant identity: whenever `lam ≠ 0` and `d i ≠ 0`,
`f (x + lam • d) - f x = lam * ⟪d, discreteGradient f x d e z lam ω i⟫_ℝ`. -/
theorem sub_eq_mul_inner_discreteGradient (f : Euc n → ℝ) (x d e : Euc n) (z : ℝ → ℝ) {lam : ℝ}
    (ω : ℝ) {i : Fin n} (hlam : lam ≠ 0) (hdi : d i ≠ 0) :
    f (x + lam • d) - f x = lam * ⟪d, discreteGradient f x d e z lam ω i⟫_ℝ := by
  set g := discreteGradient f x d e z lam ω i
  have hinner : ⟪d, g⟫_ℝ = g i * d i + ∑ m ∈ Finset.univ.erase i, g m * d m := by
    rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  have hgi : g i * (lam * d i) =
      f (x + lam • d) - f x - lam * ∑ m ∈ Finset.univ.erase i, g m * d m := by
    dsimp [g]; rw [discreteGradient_apply_self, div_mul_cancel₀ _ (mul_ne_zero hlam hdi)]
  calc f (x + lam • d) - f x
      = g i * (lam * d i) + lam * ∑ m ∈ Finset.univ.erase i, g m * d m := by linarith
    _ = lam * (g i * d i + ∑ m ∈ Finset.univ.erase i, g m * d m) := by ring
    _ = lam * ⟪d, g⟫_ℝ := by rw [hinner]

/-! ### Discrete-Gradient Sets, Lipschitz Bounds, Optimality, and Descent -/

/-- Parameterized discrete-gradient set `V_{z, ω}(x, λ)` with fixed `(z, ω)` and directions/vertices
ranging over `D × G`. -/
def discreteGradientSetParam (f : Euc n → ℝ) (z : ℝ → ℝ) (ω : ℝ) (x : Euc n) (lam : ℝ) :
    Set (Euc n) :=
  closure (convexHull ℝ {g | ∃ d ∈ unitDirections n, ∃ i, IsMaxAbsCoord d i ∧
    ∃ e ∈ hypercubeVertices n, g = discreteGradient f x d e z lam ω i})
/-- Definitional unfolding of `discreteGradientSetParam`. -/
theorem discreteGradientSetParam_def (f : Euc n → ℝ) (z : ℝ → ℝ) (ω : ℝ) (x : Euc n) (lam : ℝ) :
    discreteGradientSetParam f z ω x lam =
      closure (convexHull ℝ {g | ∃ d ∈ unitDirections n, ∃ i, IsMaxAbsCoord d i ∧
        ∃ e ∈ hypercubeVertices n, g = discreteGradient f x d e z lam ω i}) := by rfl

/-- Full discrete-gradient set `V(x, λ)` taking the closed convex hull over `d ∈ D`, `e ∈ G`,
`z ∈ posInfinitesimals`, and `ω ∈ (0, 1]`. -/
def discreteGradientSetAll (f : Euc n → ℝ) (x : Euc n) (lam : ℝ) : Set (Euc n) :=
  closure (convexHull ℝ {g | ∃ d ∈ unitDirections n, ∃ i, IsMaxAbsCoord d i ∧
    ∃ e ∈ hypercubeVertices n, ∃ z ∈ posInfinitesimals, ∃ ω ∈ Set.Ioc (0 : ℝ) 1,
      g = discreteGradient f x d e z lam ω i})
/-- Definitional unfolding of `discreteGradientSetAll`. -/
theorem discreteGradientSetAll_def (f : Euc n → ℝ) (x : Euc n) (lam : ℝ) :
    discreteGradientSetAll f x lam =
      closure (convexHull ℝ {g | ∃ d ∈ unitDirections n, ∃ i, IsMaxAbsCoord d i ∧
        ∃ e ∈ hypercubeVertices n, ∃ z ∈ posInfinitesimals, ∃ ω ∈ Set.Ioc (0 : ℝ) 1,
          g = discreteGradient f x d e z lam ω i}) := by rfl

private lemma mem_discreteGradientSetParam_of_generator {f : Euc n → ℝ} {x d e : Euc n}
    {z : ℝ → ℝ} {lam ω : ℝ} {i : Fin n} (hd : d ∈ unitDirections n) (hi : IsMaxAbsCoord d i)
    (he : e ∈ hypercubeVertices n) :
    discreteGradient f x d e z lam ω i ∈ discreteGradientSetParam f z ω x lam :=
  subset_closure (subset_convexHull ℝ _ ⟨d, hd, i, hi, e, he, rfl⟩)

/-- Whenever `z ∈ posInfinitesimals` and `ω ∈ (0, 1]`, `discreteGradientSetParam f z ω x lam` is
contained in `discreteGradientSetAll f x lam`. -/
theorem discreteGradientSetParam_subset_discreteGradientSetAll {f : Euc n → ℝ} {z : ℝ → ℝ}
    {ω : ℝ} (hz : z ∈ posInfinitesimals) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (x : Euc n) (lam : ℝ) :
    discreteGradientSetParam f z ω x lam ⊆ discreteGradientSetAll f x lam :=
  closure_mono <| convexHull_mono fun _ ⟨d, hd, i, hi, e, he, hg⟩ ↦
    ⟨d, hd, i, hi, e, he, z, hz, ω, hω, hg⟩

end DiscreteGradientCore

/-- Explicit dimension-dependent Lipschitz constant `C(n) = √(n^3 + n)` bounding discrete
gradients of globally Lipschitz functions. -/
noncomputable def dgLipschitzConst (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) ^ 3 + n)
/-- Definitional unfolding of `dgLipschitzConst`. -/
theorem dgLipschitzConst_def (n : ℕ) : dgLipschitzConst n = Real.sqrt ((n : ℝ) ^ 3 + n) := by rfl
/-- Positivity of `dgLipschitzConst n` in nonzero dimension `[NeZero n]`. -/
theorem dgLipschitzConst_pos (n : ℕ) [NeZero n] : 0 < dgLipschitzConst n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  exact Real.sqrt_pos.2 (by positivity)

section PropertiesAndConsistency

variable {n : ℕ}

private lemma abs_sum_erase_mul_unit_le {d : Euc n} (hd : d ∈ unitDirections n) (i : Fin n)
    {a : Fin n → ℝ} {B : ℝ} (ha : ∀ m : Fin n, m ≠ i → |a m| ≤ B) :
    |∑ m ∈ Finset.univ.erase i, a m * d m| ≤ ((Finset.univ.erase i).card : ℝ) * B := by
  calc |∑ m ∈ Finset.univ.erase i, a m * d m|
      ≤ ∑ m ∈ Finset.univ.erase i, |a m * d m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.univ.erase i, B := Finset.sum_le_sum fun m hm ↦ by
        rw [abs_mul]
        have hdm : |d m| ≤ 1 := (abs_coord_le_norm d m).trans_eq (mem_unitDirections_iff.1 hd)
        nlinarith [ha m (Finset.ne_of_mem_erase hm), abs_nonneg (a m)]
    _ = ((Finset.univ.erase i).card : ℝ) * B := by simp

/-- Global `L`-Lipschitz bound on individual discrete gradients:
`‖discreteGradient f x d e z lam ω i‖ ≤ dgLipschitzConst n * L`. -/
theorem norm_discreteGradient_le_mul_lipschitz {f : Euc n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {x d e : Euc n} {z : ℝ → ℝ} {lam ω : ℝ} {i : Fin n} (hd : d ∈ unitDirections n)
    (hi : IsMaxAbsCoord d i) (he : e ∈ hypercubeVertices n) (hlam : 0 < lam) (hz : 0 < z lam)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    ‖discreteGradient f x d e z lam ω i‖ ≤ dgLipschitzConst n * (L : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  set g := discreteGradient f x d e z lam ω i
  have hoff : ∀ j : Fin n, j ≠ i → |g j| ≤ (L : ℝ) := fun j hji ↦ by
    have hden_pos : 0 < |z lam * ω ^ (j.val + 1) * e j| := by
      rw [abs_mul, abs_mul, he j, mul_one, abs_of_pos hz, abs_of_pos (pow_pos hω.1 _)]
      exact mul_pos hz (pow_pos hω.1 _)
    rw [discreteGradient_apply_of_ne f x d e z lam ω hji, abs_div, div_le_iff₀ hden_pos]
    have hstep := hf.dist_le_mul (dgEvalPoint x d e z lam ω j.succ)
      (dgEvalPoint x d e z lam ω j.castSucc)
    rwa [Real.dist_eq, dist_eq_norm, dgEvalPoint_succ_sub_castSucc, norm_smul, Real.norm_eq_abs,
      norm_euclideanSingle_one, mul_one] at hstep
  have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.2 ((Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin n))
  have hgi : |g i| ≤ (n : ℝ) * Real.sqrt n * (L : ℝ) := by
    have hdi_lb := one_div_sqrt_le_abs_of_isMaxAbsCoord hd hi
    have hdi_pos : 0 < |d i| := (div_pos zero_lt_one (Real.sqrt_pos.2 hn_pos)).trans_le hdi_lb
    have hsec : |f (x + lam • d) - f x| ≤ (L : ℝ) * lam := by
      have h := hf.dist_le_mul (x + lam • d) x
      rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le,
        mem_unitDirections_iff.1 hd, mul_one] at h
    have hsum : |∑ m ∈ Finset.univ.erase i, g m * d m| ≤ ((n - 1 : ℕ) : ℝ) * (L : ℝ) := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using
        abs_sum_erase_mul_unit_le hd i hoff
    have hcard : 1 + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.one_le_of_lt i.isLt)
    have hnum : |f (x + lam • d) - f x - lam * ∑ m ∈ Finset.univ.erase i, g m * d m| ≤
        lam * ((n : ℝ) * (L : ℝ)) := by
      calc |f (x + lam • d) - f x - lam * ∑ m ∈ Finset.univ.erase i, g m * d m|
          ≤ |f (x + lam • d) - f x| + |lam * ∑ m ∈ Finset.univ.erase i, g m * d m| := abs_sub _ _
        _ ≤ (L : ℝ) * lam + lam * (((n - 1 : ℕ) : ℝ) * (L : ℝ)) := by
            rw [abs_mul, abs_of_pos hlam]
            exact add_le_add hsec (mul_le_mul_of_nonneg_left hsum hlam.le)
        _ = lam * ((n : ℝ) * (L : ℝ)) := by rw [← hcard]; ring
    dsimp [g]
    rw [discreteGradient_apply_self, abs_div, abs_mul, abs_of_pos hlam,
      div_le_iff₀ (mul_pos hlam hdi_pos)]
    have h1 : (n : ℝ) * (L : ℝ) ≤ (n : ℝ) * Real.sqrt n * (L : ℝ) * |d i| := by
      have hmul := mul_le_mul_of_nonneg_left hdi_lb
        (by positivity : 0 ≤ (n : ℝ) * Real.sqrt n * (L : ℝ))
      rwa [show (n : ℝ) * Real.sqrt n * (L : ℝ) * (1 / Real.sqrt n) = (n : ℝ) * (L : ℝ) by
        have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'; field_simp] at hmul
    nlinarith
  have hsq : ‖g‖ ^ 2 ≤ (dgLipschitzConst n * (L : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      dgLipschitzConst_def, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : ‖g i‖ ^ 2 ≤ (n : ℝ) ^ 3 * (L : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs]
      calc |g i| ^ 2 ≤ ((n : ℝ) * Real.sqrt n * (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hgi 2
        _ = (n : ℝ) ^ 2 * (Real.sqrt n) ^ 2 * (L : ℝ) ^ 2 := by ring
        _ = (n : ℝ) ^ 3 * (L : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; ring
    have h2 : ∑ m ∈ Finset.univ.erase i, ‖g m‖ ^ 2 ≤ (n : ℝ) * (L : ℝ) ^ 2 := by
      calc ∑ m ∈ Finset.univ.erase i, ‖g m‖ ^ 2
          ≤ ∑ _m ∈ Finset.univ.erase i, (L : ℝ) ^ 2 := Finset.sum_le_sum fun m hm ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hoff m (Finset.ne_of_mem_erase hm)) 2
        _ = ((Finset.univ.erase i).card : ℝ) * (L : ℝ) ^ 2 := by simp
        _ ≤ (n : ℝ) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    linarith [show (n : ℝ) ^ 3 * (L : ℝ) ^ 2 + (n : ℝ) * (L : ℝ) ^ 2 =
      ((n : ℝ) ^ 3 + n) * (L : ℝ) ^ 2 by ring]
  have hnn : 0 ≤ dgLipschitzConst n * (L : ℝ) := by
    rw [dgLipschitzConst_def]; exact mul_nonneg (Real.sqrt_nonneg _) L.coe_nonneg
  exact (abs_le_of_sq_le_sq' hsq hnn).2

/-- Boundedness of the full discrete-gradient set `V(x, λ) ⊆ closedBall 0 (C(n) * L)` for globally
`L`-Lipschitz `f` and `0 < λ`. -/
theorem discreteGradientSetAll_subset_closedBall {f : Euc n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (x : Euc n) {lam : ℝ} (hlam : 0 < lam) :
    discreteGradientSetAll f x lam ⊆ Metric.closedBall 0 (dgLipschitzConst n * (L : ℝ)) := by
  refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 _)) Metric.isClosed_closedBall
  rintro g ⟨d, hd, i, hi, e, he, z, hz, ω, hω, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_discreteGradient_le_mul_lipschitz hf hd hi he hlam (hz.1 lam hlam) hω

/-- Boundedness of the parameterized discrete-gradient set
`discreteGradientSetParam f z ω x lam ⊆ closedBall 0 (C(n) * L)` for globally `L`-Lipschitz `f`. -/
theorem discreteGradientSetParam_subset_closedBall {f : Euc n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {z : ℝ → ℝ} (hz : z ∈ posInfinitesimals)
    {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (x : Euc n) {lam : ℝ} (hlam : 0 < lam) :
    discreteGradientSetParam f z ω x lam ⊆
      Metric.closedBall 0 (dgLipschitzConst n * (L : ℝ)) :=
  (discreteGradientSetParam_subset_discreteGradientSetAll hz hω x lam).trans
    (discreteGradientSetAll_subset_closedBall hf x hlam)

private lemma inner_neg_inv_norm_smul_le_of_minNorm {S : Set (Euc n)} (hconv : Convex ℝ S)
    {v : Euc n} (hv : v ∈ S) (hv_ne : v ≠ 0) (hmin : ∀ u ∈ S, ‖v‖ ≤ ‖u‖) {u : Euc n} (hu : u ∈ S) :
    ⟪-‖v‖⁻¹ • v, u⟫_ℝ ≤ -‖v‖ := by
  have hv_near : v ∈ VariationalAnalysis.nearestPts S 0 := by
    rw [VariationalAnalysis.mem_nearestPts_iff]
    exact ⟨hv, fun w hw ↦ by simpa [dist_zero_left] using hmin w hw⟩
  have hvi :=
    ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hconv).1 hv_near).2 u hu
  have hle : ⟪-v, u⟫_ℝ ≤ -‖v‖ ^ 2 := by
    rw [zero_sub, inner_sub_right, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]
      at hvi
    rw [inner_neg_left]; linarith
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  rw [neg_smul, ← smul_neg, real_inner_smul_left]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
  rwa [show ‖v‖⁻¹ * -‖v‖ ^ 2 = -‖v‖ by rw [sq]; field_simp [hpos.ne']] at hmul

/-- Bagirov's descent direction bound for `discreteGradientSetParam`: if `vLam ≠ 0` minimizes
`‖u‖` over `discreteGradientSetParam f z ω x lam` and `0 < lam`, then stepping along the unit
direction `-‖vLam‖⁻¹ • vLam` decreases `f` by at least `lam * ‖vLam‖`. -/
theorem descent_of_minNorm_discreteGradientSetParam [NeZero n] {f : Euc n → ℝ} {z : ℝ → ℝ}
    {ω : ℝ} {x vLam : Euc n} {lam : ℝ} (hlam : 0 < lam)
    (hv : vLam ∈ discreteGradientSetParam f z ω x lam) (hv_ne : vLam ≠ 0)
    (hmin : ∀ u ∈ discreteGradientSetParam f z ω x lam, ‖vLam‖ ≤ ‖u‖) :
    f (x + lam • (-‖vLam‖⁻¹ • vLam)) - f x ≤ -lam * ‖vLam‖ := by
  set d := -‖vLam‖⁻¹ • vLam
  have hd_unit : d ∈ unitDirections n := by
    rw [mem_unitDirections_iff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv_ne)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
  let i := maxAbsCoord d; have hi := isMaxAbsCoord_maxAbsCoord d
  have hg_mem := mem_discreteGradientSetParam_of_generator (f := f) (x := x) (z := z) (lam := lam)
    (ω := ω) hd_unit hi (onesVertex_mem_hypercubeVertices n)
  have hconv : Convex ℝ (discreteGradientSetParam f z ω x lam) := by
    rw [discreteGradientSetParam_def]; exact (convex_convexHull ℝ _).closure
  have hinner := inner_neg_inv_norm_smul_le_of_minNorm hconv hv hv_ne hmin hg_mem
  rw [sub_eq_mul_inner_discreteGradient f x d (onesVertex n) z ω hlam.ne'
    (coord_ne_zero_of_isMaxAbsCoord hd_unit hi)]; nlinarith

/-- Bagirov's descent direction bound for the full discrete-gradient set
`discreteGradientSetAll f x lam`. -/
theorem descent_of_minNorm_discreteGradientSetAll [NeZero n] {f : Euc n → ℝ} {x vLam : Euc n}
    {lam : ℝ} (hlam : 0 < lam) (hv : vLam ∈ discreteGradientSetAll f x lam) (hv_ne : vLam ≠ 0)
    (hmin : ∀ u ∈ discreteGradientSetAll f x lam, ‖vLam‖ ≤ ‖u‖) :
    f (x + lam • (-‖vLam‖⁻¹ • vLam)) - f x ≤ -lam * ‖vLam‖ := by
  set d := -‖vLam‖⁻¹ • vLam
  have hd_unit : d ∈ unitDirections n := by
    rw [mem_unitDirections_iff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv_ne)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
  let i := maxAbsCoord d; have hi := isMaxAbsCoord_maxAbsCoord d
  have hg_mem : discreteGradient f x d (onesVertex n) (fun t ↦ t ^ 2) lam 1 i ∈
      discreteGradientSetAll f x lam :=
    discreteGradientSetParam_subset_discreteGradientSetAll sq_mem_posInfinitesimals
      ⟨zero_lt_one, le_rfl⟩ x lam
      (mem_discreteGradientSetParam_of_generator hd_unit hi (onesVertex_mem_hypercubeVertices n))
  have hconv : Convex ℝ (discreteGradientSetAll f x lam) := by
    rw [discreteGradientSetAll_def]; exact (convex_convexHull ℝ _).closure
  have hinner := inner_neg_inv_norm_smul_le_of_minNorm hconv hv hv_ne hmin hg_mem
  rw [sub_eq_mul_inner_discreteGradient f x d (onesVertex n) (fun t ↦ t ^ 2) 1 hlam.ne'
    (coord_ne_zero_of_isMaxAbsCoord hd_unit hi)]; nlinarith

/-- Necessary discrete-gradient optimality condition at a local minimizer `xStar`: for all
sufficiently small `λ > 0`, `0 ∈ discreteGradientSetParam f z ω xStar λ`. -/
theorem zero_mem_discreteGradientSetParam_of_isLocalMin [NeZero n] {f : Euc n → ℝ} {xStar : Euc n}
    (hmin : IsLocalMin f xStar) (z : ℝ → ℝ) (ω : ℝ) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀,
      (0 : Euc n) ∈ discreteGradientSetParam f z ω xStar lam := by
  obtain ⟨lam₀, hlam₀, hball⟩ := Metric.mem_nhds_iff.1 hmin
  refine ⟨lam₀, hlam₀, fun lam ⟨hlam_pos, hlam_lt⟩ ↦ ?_⟩
  by_contra h0_notMem
  let S := discreteGradientSetParam f z ω xStar lam
  have hSne : S.Nonempty := by
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let d₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
    have hd₀ : d₀ ∈ unitDirections n := by simp [d₀, mem_unitDirections_iff]
    have hi₀ : IsMaxAbsCoord d₀ i₀ := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; exact le_rfl
      · simp [d₀, hj]
    exact ⟨_, mem_discreteGradientSetParam_of_generator hd₀ hi₀
      (onesVertex_mem_hypercubeVertices n)⟩
  obtain ⟨vLam, hv_near, -⟩ := VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    hSne isClosed_closure ((convex_convexHull ℝ _).closure) 0
  obtain ⟨hv_mem, hv_le⟩ := VariationalAnalysis.mem_nearestPts_iff.1 hv_near
  have hv_ne : vLam ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hv_mem)
  have hdesc := descent_of_minNorm_discreteGradientSetParam hlam_pos hv_mem hv_ne
    fun u hu ↦ by simpa [dist_zero_left] using hv_le u hu
  set d := -‖vLam‖⁻¹ • vLam
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
  have hx_ball : xStar + lam • d ∈ Metric.ball xStar lam₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hlam_pos.le, hd_norm, mul_one]; exact hlam_lt
  have hge : f xStar ≤ f (xStar + lam • d) := hball hx_ball
  nlinarith [mul_pos hlam_pos (norm_pos_iff.2 hv_ne)]

/-- Necessary discrete-gradient optimality condition at a local minimizer `xStar` for the full
discrete-gradient set `V(xStar, λ)`. -/
theorem zero_mem_discreteGradientSetAll_of_isLocalMin [NeZero n] {f : Euc n → ℝ} {xStar : Euc n}
    (hmin : IsLocalMin f xStar) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, (0 : Euc n) ∈ discreteGradientSetAll f xStar lam := by
  obtain ⟨lam₀, hlam₀, hmem⟩ :=
    zero_mem_discreteGradientSetParam_of_isLocalMin hmin (fun t ↦ t ^ 2) 1
  exact ⟨lam₀, hlam₀, fun lam hlam ↦
    discreteGradientSetParam_subset_discreteGradientSetAll sq_mem_posInfinitesimals
      ⟨zero_lt_one, le_rfl⟩ xStar lam (hmem lam hlam)⟩

/-! ### Neighborhood Discrete-Gradient Sets, Standing Assumptions, and C¹ Consistency -/

/-- Neighborhood-based Goldstein discrete-gradient set `V_{ε, z, ω}(x, λ)` for fixed `(z, ω)`. -/
def goldsteinDGSetParam (f : Euc n → ℝ) (z : ℝ → ℝ) (ω ε : ℝ) (x : Euc n) (lam : ℝ) :
    Set (Euc n) :=
  convexHull ℝ (⋃ y ∈ Metric.closedBall x ε, discreteGradientSetParam f z ω y lam)
/-- Definitional unfolding of `goldsteinDGSetParam`. -/
theorem goldsteinDGSetParam_def (f : Euc n → ℝ) (z : ℝ → ℝ) (ω ε : ℝ) (x : Euc n) (lam : ℝ) :
    goldsteinDGSetParam f z ω ε x lam =
      convexHull ℝ (⋃ y ∈ Metric.closedBall x ε, discreteGradientSetParam f z ω y lam) := by rfl

/-- Neighborhood-based Goldstein discrete-gradient set `V_ε(x, λ)` built from
`discreteGradientSetAll`. -/
def goldsteinDGSetAll (f : Euc n → ℝ) (ε : ℝ) (x : Euc n) (lam : ℝ) : Set (Euc n) :=
  convexHull ℝ (⋃ y ∈ Metric.closedBall x ε, discreteGradientSetAll f y lam)
/-- Definitional unfolding of `goldsteinDGSetAll`. -/
theorem goldsteinDGSetAll_def (f : Euc n → ℝ) (ε : ℝ) (x : Euc n) (lam : ℝ) :
    goldsteinDGSetAll f ε x lam =
      convexHull ℝ (⋃ y ∈ Metric.closedBall x ε, discreteGradientSetAll f y lam) := by rfl

/-- Monotonicity from `goldsteinDGSetParam` into `goldsteinDGSetAll` for `z ∈ posInfinitesimals`
and `ω ∈ (0, 1]`. -/
theorem goldsteinDGSetParam_subset_goldsteinDGSetAll {f : Euc n → ℝ} {z : ℝ → ℝ} {ω : ℝ}
    (hz : z ∈ posInfinitesimals) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (ε : ℝ) (x : Euc n) (lam : ℝ) :
    goldsteinDGSetParam f z ω ε x lam ⊆ goldsteinDGSetAll f ε x lam :=
  convexHull_mono <| Set.biUnion_mono Subset.rfl fun y _ ↦
    discreteGradientSetParam_subset_discreteGradientSetAll hz hω y lam

/-- Uniform pointwise Clarke consistency over `closedBall x ε` implies Goldstein consistency for
`goldsteinDGSetParam`. -/
theorem goldsteinDGSetParam_subset_goldsteinSubdiff_add_closedBall {f : Euc n → ℝ} {z : ℝ → ℝ}
    {ω ε lam δ : ℝ} {x : Euc n}
    (hunif : ∀ y ∈ Metric.closedBall x ε, discreteGradientSetParam f z ω y lam ⊆
      NonsmoothOptimization.clarkeGradSet f y + Metric.closedBall 0 δ) :
    goldsteinDGSetParam f z ω ε x lam ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δ := by
  refine convexHull_min ?_ ((convex_goldsteinSubdiff f ε x).add (convex_closedBall 0 δ))
  rintro g hg; rcases Set.mem_iUnion₂.1 hg with ⟨y, hy, hgy⟩
  exact Set.add_subset_add_right (fun u hu ↦
    NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f ε x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨y, hy, hu⟩)) (hunif y hy hgy)

/-- Uniform pointwise Clarke consistency over `closedBall x ε` implies Goldstein consistency for
`goldsteinDGSetAll`. -/
theorem goldsteinDGSetAll_subset_goldsteinSubdiff_add_closedBall {f : Euc n → ℝ} {ε lam δ : ℝ}
    {x : Euc n}
    (hunif : ∀ y ∈ Metric.closedBall x ε, discreteGradientSetAll f y lam ⊆
      NonsmoothOptimization.clarkeGradSet f y + Metric.closedBall 0 δ) :
    goldsteinDGSetAll f ε x lam ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δ := by
  refine convexHull_min ?_ ((convex_goldsteinSubdiff f ε x).add (convex_closedBall 0 δ))
  rintro g hg; rcases Set.mem_iUnion₂.1 hg with ⟨y, hy, hgy⟩
  exact Set.add_subset_add_right (fun u hu ↦
    NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f ε x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨y, hy, hu⟩)) (hunif y hy hgy)

/-- The initial sublevel set `{x | f x ≤ f x₀}` at `x₀`. -/
def initialLevelSet (f : Euc n → ℝ) (x₀ : Euc n) : Set (Euc n) := {x | f x ≤ f x₀}
/-- Definitional unfolding of `initialLevelSet`. -/
theorem initialLevelSet_def (f : Euc n → ℝ) (x₀ : Euc n) :
    initialLevelSet f x₀ = {x | f x ≤ f x₀} := by rfl
/-- Membership characterization of `initialLevelSet`. -/
@[simp, grind =] theorem mem_initialLevelSet_iff {f : Euc n → ℝ} {x₀ x : Euc n} :
    x ∈ initialLevelSet f x₀ ↔ f x ≤ f x₀ := by rfl
/-- The reference point `x₀` belongs to `initialLevelSet f x₀`. -/
theorem self_mem_initialLevelSet (f : Euc n → ℝ) (x₀ : Euc n) :
    x₀ ∈ initialLevelSet f x₀ := by simp

/-- For locally Lipschitz `f`, any bounded initial sublevel set `initialLevelSet f x₀` is
compact. -/
theorem isCompact_initialLevelSet_of_locallyLipschitz {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x₀ : Euc n} (hbd : Bornology.IsBounded (initialLevelSet f x₀)) :
    IsCompact (initialLevelSet f x₀) := by
  rw [initialLevelSet_def] at hbd ⊢
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hf.continuous) hbd

/-- Neighborhood discrete-gradient consistency property for fixed `(z, ω)`: for every `x` and
`δ > 0`, nearby points `y` and small steps `λ > 0` satisfy
`discreteGradientSetParam f z ω y λ ⊆ clarkeGradBall f δ x + closedBall 0 δ`. -/
def IsClarkeDGConsistent (f : Euc n → ℝ) (z : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
    discreteGradientSetParam f z ω y lam ⊆
      NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ
/-- Definitional unfolding of `IsClarkeDGConsistent`. -/
theorem isClarkeDGConsistent_def (f : Euc n → ℝ) (z : ℝ → ℝ) (ω : ℝ) :
    IsClarkeDGConsistent f z ω =
      (∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
        discreteGradientSetParam f z ω y lam ⊆
          NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ) := by rfl
/-- Logical characterization of `IsClarkeDGConsistent`. -/
@[simp, grind =] theorem isClarkeDGConsistent_iff {f : Euc n → ℝ} {z : ℝ → ℝ} {ω : ℝ} :
    IsClarkeDGConsistent f z ω ↔
      ∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
        discreteGradientSetParam f z ω y lam ⊆
          NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ := by rfl

/-- Literal union-over-`P` discrete-gradient consistency predicate using `discreteGradientSetAll`.
-/
def IsClarkeDGConsistentAll (f : Euc n → ℝ) : Prop :=
  ∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
    discreteGradientSetAll f y lam ⊆
      NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ
/-- Definitional unfolding of `IsClarkeDGConsistentAll`. -/
theorem isClarkeDGConsistentAll_def (f : Euc n → ℝ) :
    IsClarkeDGConsistentAll f =
      (∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
        discreteGradientSetAll f y lam ⊆
          NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ) := by rfl
/-- Logical characterization of `IsClarkeDGConsistentAll`. -/
@[simp, grind =] theorem isClarkeDGConsistentAll_iff {f : Euc n → ℝ} :
    IsClarkeDGConsistentAll f ↔
      ∀ x : Euc n, ∀ δ > 0, ∃ lam₀ > 0, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ lam ∈ Set.Ioo 0 lam₀,
        discreteGradientSetAll f y lam ⊆
          NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ := by rfl

private lemma norm_dgOffsetVec_le {e : Euc n} {ω : ℝ} (he : e ∈ hypercubeVertices n)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (k : Fin (n + 1)) : ‖dgOffsetVec e ω k‖ ≤ Real.sqrt n := by
  refine (norm_le_sqrt_mul_of_forall_abs_le zero_le_one fun m ↦ ?_).trans_eq (mul_one _)
  rw [dgOffsetVec_apply]
  split_ifs
  · rw [abs_mul, he m, mul_one, abs_of_pos (pow_pos hω.1 _)]; exact pow_le_one₀ hω.1.le hω.2
  · simp

private lemma exists_mem_Ioo_sub_eq_mul_inner_gradient {f : Euc n → ℝ} (hdiff : Differentiable ℝ f)
    (p u : Euc n) {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Set.Ioo 0 h, f (p + h • u) - f p = h * ⟪gradient f (p + s • u), u⟫_ℝ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ f (p + t • u))
      ⟪gradient f (p + s • u), u⟫_ℝ s := fun s ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add p
    have hcomp := HasFDerivAt.comp_hasDerivAt (x := s) (hdiff (p + s • u)).hasFDerivAt hline
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hcomp
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ f (p + t • u))
    (fun t ↦ ⟪gradient f (p + t • u), u⟫_ℝ) hh
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  rw [sub_zero, zero_smul, add_zero, eq_div_iff hh.ne'] at hslope
  exact ⟨s, hs, by linarith⟩

/-- Every continuously differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`[NeZero n]`)
satisfies the neighborhood discrete-gradient consistency property `IsClarkeDGConsistent f z ω` for
any `z ∈ posInfinitesimals` and `ω ∈ (0, 1]`. -/
theorem isClarkeDGConsistent_of_contDiff [NeZero n] {f : Euc n → ℝ} (hf : ContDiff ℝ 1 f)
    {z : ℝ → ℝ} (hz : z ∈ posInfinitesimals) {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    IsClarkeDGConsistent f z ω := by
  intro x δ hδ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos n))
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_grad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hgx_ball : gradient f x ∈ NonsmoothOptimization.clarkeGradBall f δ x := by
    have hstrict : HasStrictFDerivAt f
        (InnerProductSpace.toDual ℝ (Euc n) (gradient f x)) x := by
      simpa [gradient] using (hf.contDiffAt (x := x)).hasStrictFDerivAt_fderiv one_ne_zero
    refine NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨x, Metric.mem_closedBall_self hδ.le, ?_⟩
    rw [hstrict.clarkeGradSet_eq_singleton]; exact rfl
  let η : ℝ := δ / ((n : ℝ) * (1 + (n : ℝ)))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  obtain ⟨r, hr_pos, hr_grad⟩ := Metric.continuousAt_iff.1 hcont_grad.continuousAt η hη_pos
  have hz_small : {lam : ℝ | z lam * (Real.sqrt n + 1) < r / 3} ∈ nhdsWithin 0 (Set.Ioi 0) := by
    have hlim : Filter.Tendsto (fun lam ↦ z lam * (Real.sqrt n + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_zero_of_mem_posInfinitesimals hz).mul_const (Real.sqrt n + 1)
    exact hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨lam₁, hlam₁_pos, hlam₁⟩ := Metric.mem_nhdsWithin_iff.1 hz_small
  refine ⟨min lam₁ (r / 3), lt_min hlam₁_pos (by positivity), r / 3, by positivity,
    fun y hy lam ⟨hlam_pos, hlam_lt⟩ ↦ ?_⟩
  have hlam_r : lam < r / 3 := hlam_lt.trans_le (min_le_right _ _)
  have hz_r : z lam * (Real.sqrt n + 1) < r / 3 := hlam₁ ⟨by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hlam_pos] using
      hlam_lt.trans_le (min_le_left _ _), hlam_pos⟩
  have hsub_cb : Metric.closedBall (gradient f x) δ ⊆
      NonsmoothOptimization.clarkeGradBall f δ x + Metric.closedBall 0 δ := fun v hv ↦
    ⟨gradient f x, hgx_ball, v - gradient f x,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hv, add_sub_cancel _ _⟩
  refine (closure_minimal (convexHull_min ?_ (convex_closedBall _ _))
    Metric.isClosed_closedBall).trans hsub_cb
  rintro g ⟨d, hd, i, hi, e, he, rfl⟩
  let gv := discreteGradient f y d e z lam ω i
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hoff_err : ∀ j : Fin n, j ≠ i → |gv j - gradient f x j| ≤ η := fun j hji ↦ by
    let hj_step : ℝ := z lam * ω ^ (j.val + 1) * e j
    have hstep_ne : hj_step ≠ 0 := mul_ne_zero
      (mul_ne_zero (hz.1 lam hlam_pos).ne' (pow_pos hω.1 _).ne')
      (coord_ne_zero_of_mem_hypercubeVertices he j)
    let p := dgEvalPoint y d e z lam ω j.castSucc
    let u := hj_step • EuclideanSpace.single j (1 : ℝ)
    obtain ⟨s, ⟨hs0, hs1⟩, hmvt⟩ := exists_mem_Ioo_sub_eq_mul_inner_gradient hdiff p u zero_lt_one
    have hp_succ : dgEvalPoint y d e z lam ω j.succ = p + (1 : ℝ) • u := by
      rw [one_smul]; exact sub_eq_iff_eq_add'.1 (dgEvalPoint_succ_sub_castSucc y d e z lam ω j)
    have hgj_eq : gv j = gradient f (p + s • u) j := by
      have h1 : f (dgEvalPoint y d e z lam ω j.succ) - f p =
          hj_step * gradient f (p + s • u) j := by
        rw [hp_succ, hmvt, one_mul, show u = hj_step • EuclideanSpace.single j (1 : ℝ) from rfl,
          real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      dsimp [gv]
      rw [discreteGradient_apply_of_ne f y d e z lam ω hji,
        show dgEvalPoint y d e z lam ω j.castSucc = p from rfl, h1]
      exact mul_div_cancel_left₀ _ hstep_ne
    have hws_ball : p + s • u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hp_sub : p + s • u - x =
          (y - x) + lam • d + z lam • dgOffsetVec e ω j.castSucc + s • u := by
        simp only [p, dgEvalPoint_def]; abel
      have hu_norm : ‖u‖ ≤ z lam := by
        rw [norm_smul, Real.norm_eq_abs, norm_euclideanSingle_one, mul_one, abs_mul, abs_mul, he j,
          mul_one, abs_of_pos (hz.1 lam hlam_pos), abs_of_pos (pow_pos hω.1 _)]
        exact mul_le_of_le_one_right (hz.1 lam hlam_pos).le (pow_le_one₀ hω.1.le hω.2)
      rw [hp_sub]
      have hb1 := norm_add_le ((y - x) + lam • d + z lam • dgOffsetVec e ω j.castSucc) (s • u)
      have hb2 := norm_add_le ((y - x) + lam • d) (z lam • dgOffsetVec e ω j.castSucc)
      have hb3 := norm_add_le (y - x) (lam • d)
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, mem_unitDirections_iff.1 hd, mul_one] at hb3
      rw [norm_smul, Real.norm_of_nonneg (hz.1 lam hlam_pos).le] at hb2
      rw [norm_smul, Real.norm_of_nonneg hs0.le] at hb1
      have hc1 := mul_le_mul_of_nonneg_left (norm_dgOffsetVec_le he hω j.castSucc)
        (hz.1 lam hlam_pos).le
      have hc2 : s * ‖u‖ ≤ z lam :=
        (mul_le_of_le_one_left (norm_nonneg u) hs1.le).trans hu_norm
      have hy' : ‖y - x‖ < r / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    rw [hgj_eq, ← PiLp.sub_apply]
    exact (abs_coord_le_norm _ j).trans (by simpa [dist_eq_norm] using (hr_grad hws_ball).le)
  have hsec_err : |(f (y + lam • d) - f y) / lam - ⟪d, gradient f x⟫_ℝ| ≤ η := by
    obtain ⟨t, ⟨ht0, ht1⟩, hmvt⟩ := exists_mem_Ioo_sub_eq_mul_inner_gradient hdiff y d hlam_pos
    have hslope' : (f (y + lam • d) - f y) / lam = ⟪d, gradient f (y + t • d)⟫_ℝ := by
      rw [hmvt, mul_div_cancel_left₀ _ hlam_pos.ne', real_inner_comm]
    have hyt_ball : y + t • d ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show y + t • d - x = (y - x) + t • d by abel]
      have hy' : ‖y - x‖ < r / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htd : ‖t • d‖ < r / 3 := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_unitDirections_iff.1 hd, mul_one]
        exact ht1.trans hlam_r
      exact (norm_add_le _ _).trans_lt ((add_lt_add hy' htd).trans (by linarith))
    rw [hslope', ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [mem_unitDirections_iff.1 hd, one_mul]
          simpa [dist_eq_norm] using (hr_grad hyt_ball).le)
  have hgi_err : |gv i - gradient f x i| ≤ Real.sqrt n * (1 + (n : ℝ)) * η := by
    have hsec_eq : (f (y + lam • d) - f y) / lam = ⟪d, gv⟫_ℝ := by
      rw [sub_eq_mul_inner_discreteGradient f y d e z ω hlam_pos.ne'
        (coord_ne_zero_of_isMaxAbsCoord hd hi), mul_div_cancel_left₀ _ hlam_pos.ne']
    have hdiff_inner : ⟪d, gv⟫_ℝ - ⟪d, gradient f x⟫_ℝ =
        (gv i - gradient f x i) * d i +
          ∑ m ∈ Finset.univ.erase i, (gv m - gradient f x m) * d m := by
      rw [← inner_sub_right, PiLp.inner_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp
    have hprod_le : |(gv i - gradient f x i) * d i| ≤ (1 + (n : ℝ)) * η := by
      have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.2 ((Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin n))
      have hsum_le : |∑ m ∈ Finset.univ.erase i, (gv m - gradient f x m) * d m| ≤
          (n : ℝ) * η :=
        (abs_sum_erase_mul_unit_le hd i hoff_err).trans
          (mul_le_mul_of_nonneg_right hcard_le hη_pos.le)
      have heq_i : (gv i - gradient f x i) * d i =
          ((f (y + lam • d) - f y) / lam - ⟪d, gradient f x⟫_ℝ) -
            ∑ m ∈ Finset.univ.erase i, (gv m - gradient f x m) * d m := by linarith
      rw [heq_i]
      exact (abs_sub _ _).trans ((add_le_add hsec_err hsum_le).trans_eq (by ring))
    have hdi_lb := one_div_sqrt_le_abs_of_isMaxAbsCoord hd hi
    rw [abs_mul] at hprod_le
    have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.sqrt_nonneg n)
    have h1 : |gv i - gradient f x i| ≤ Real.sqrt n * (|gv i - gradient f x i| * |d i|) := by
      have hm := mul_le_mul_of_nonneg_left hdi_lb
        (mul_nonneg (Real.sqrt_nonneg n) (abs_nonneg (gv i - gradient f x i)))
      rwa [show Real.sqrt n * |gv i - gradient f x i| * (1 / Real.sqrt n) =
        |gv i - gradient f x i| by
          have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'; field_simp,
        mul_assoc] at hm
    exact h1.trans (by nlinarith)
  have hcoord_all : ∀ j : Fin n, |(gv - gradient f x) j| ≤ Real.sqrt n * (1 + (n : ℝ)) * η := by
    intro j; rw [PiLp.sub_apply]
    by_cases hji : j = i
    · subst hji; exact hgi_err
    · exact (hoff_err j hji).trans (by
        have : (1 : ℝ) ≤ Real.sqrt n * (1 + (n : ℝ)) := by nlinarith
        nlinarith)
  calc ‖gv - gradient f x‖
      ≤ Real.sqrt n * (Real.sqrt n * (1 + (n : ℝ)) * η) :=
        norm_le_sqrt_mul_of_forall_abs_le (by positivity) hcoord_all
    _ = δ := by
        dsimp [η]
        rw [show Real.sqrt n * (Real.sqrt n * (1 + (n : ℝ)) * (δ / ((n : ℝ) * (1 + (n : ℝ))))) =
          (Real.sqrt n * Real.sqrt n) * (1 + (n : ℝ)) * (δ / ((n : ℝ) * (1 + (n : ℝ)))) by ring,
          Real.mul_self_sqrt hn_pos.le]
        have hden_ne : (n : ℝ) * (1 + (n : ℝ)) ≠ 0 := by positivity
        field_simp

end PropertiesAndConsistency

/-! ### Smooth Counterexample for Union-Over-P Discrete-Gradient Consistency -/

/-- Smooth `1`-Lipschitz coercive objective `f(x) = √(1 + ‖x‖^2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def smoothHypotFun (x : Euc 2) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
/-- Definitional unfolding of `smoothHypotFun`. -/
theorem smoothHypotFun_def (x : Euc 2) : smoothHypotFun x = Real.sqrt (1 + ‖x‖ ^ 2) := by rfl

/-- `smoothHypotFun` is smooth (`C^∞`). -/
theorem contDiff_smoothHypotFun : ContDiff ℝ ⊤ smoothHypotFun :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity

/-- `smoothHypotFun` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_smoothHypotFun : LipschitzWith 1 smoothHypotFun := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, smoothHypotFun_def, smoothHypotFun_def]
  set a : ℝ := ‖x‖; set b : ℝ := ‖y‖
  have ha : 0 ≤ a := norm_nonneg x; have hb : 0 ≤ b := norm_nonneg y
  have hab_prod : 1 + a * b ≤ Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
    have hsq : (1 + a * b) ^ 2 ≤ (Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (a - b)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hdiff_sq : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) ^ 2 ≤ (a - b) ^ 2 := by
    have hprod_eq : Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) =
        Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := (Real.sqrt_mul (by positivity) _).symm
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + a ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2), hprod_eq, hab_prod]
  rw [← sq_abs (a - b)] at hdiff_sq
  exact (abs_le_of_sq_le_sq hdiff_sq (abs_nonneg _)).trans (abs_norm_sub_norm_le x y)

/-- `smoothHypotFun` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_smoothHypotFun : LocallyLipschitz smoothHypotFun :=
  lipschitzWith_one_smoothHypotFun.locallyLipschitz

/-- Every initial sublevel set of `smoothHypotFun` is bounded. -/
theorem isBounded_initialLevelSet_smoothHypotFun (x₀ : Euc 2) :
    Bornology.IsBounded (initialLevelSet smoothHypotFun x₀) := by
  refine (Metric.isBounded_closedBall (x := (0 : Euc 2)) (r := smoothHypotFun x₀)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : ‖x‖ ≤ smoothHypotFun x := by
    rw [smoothHypotFun_def]
    exact (Real.le_sqrt (norm_nonneg x) (by positivity)).2 (by linarith)
  exact hle.trans hx

/-- With fixed `(z(t), ω) = (t ^ 2, 1)`, `smoothHypotFun` satisfies `IsClarkeDGConsistent`. -/
theorem isClarkeDGConsistent_smoothHypotFun :
    IsClarkeDGConsistent smoothHypotFun (fun t ↦ t ^ 2) 1 :=
  isClarkeDGConsistent_of_contDiff (contDiff_smoothHypotFun.of_le le_top) sq_mem_posInfinitesimals
    ⟨zero_lt_one, le_rfl⟩

private lemma clarkeGradSet_smoothHypotFun (w : Euc 2) :
    NonsmoothOptimization.clarkeGradSet smoothHypotFun w = {(smoothHypotFun w)⁻¹ • w} := by
  have h1 : HasStrictFDerivAt (fun z : Euc 2 ↦ 1 + ‖z‖ ^ 2) (2 • innerSL ℝ w) w := by
    convert (hasStrictFDerivAt_const (1 : ℝ) w).add (hasStrictFDerivAt_norm_sq w) using 1; simp
  have h2 := h1.sqrt (show (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 by positivity)
  have heq : (1 / (2 * Real.sqrt (1 + ‖w‖ ^ 2))) • (2 • innerSL ℝ w) =
      InnerProductSpace.toDual ℝ (Euc 2) ((smoothHypotFun w)⁻¹ • w) := by
    ext u
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, smoothHypotFun_def]
    have hs : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  rw [heq] at h2; exact h2.clarkeGradSet_eq_singleton

/-- Counterexample to union-over-`P` discrete-gradient consistency: although `smoothHypotFun` is
`C^∞`, globally `1`-Lipschitz, and coercive, `IsClarkeDGConsistentAll smoothHypotFun` is false
because `z(t) = r * (t / lam) ^ 2 ∈ posInfinitesimals` takes an arbitrarily large value `r` at a
fixed `lam > 0`. -/
theorem not_isClarkeDGConsistentAll_smoothHypotFun : ¬ IsClarkeDGConsistentAll smoothHypotFun := by
  intro hAll
  obtain ⟨lam₀, hlam₀, ε, hε, hinc⟩ := hAll 0 (1 / 5) (by norm_num)
  set lam : ℝ := lam₀ / 2; have hlam_pos : 0 < lam := half_pos hlam₀
  have hlam_mem : lam ∈ Set.Ioo 0 lam₀ := ⟨hlam_pos, half_lt_self hlam₀⟩
  have h0_ball : (0 : Euc 2) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  set r : ℝ := 2 * lam + 4; have hr_pos : 0 < r := by positivity
  let z : ℝ → ℝ := fun t ↦ r * (t / lam) ^ 2
  have hz_mem : z ∈ posInfinitesimals := by
    refine ⟨fun t ht ↦ mul_pos hr_pos (sq_pos_of_pos (div_pos ht hlam_pos)), ?_⟩
    have hid0 : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hid : Filter.Tendsto (fun t : ℝ ↦ (r / lam ^ 2) * t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using hid0.const_mul (r / lam ^ 2)
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [z]; have hne : t ≠ 0 := ht.ne'; have hlam_ne : lam ≠ 0 := hlam_pos.ne'; field_simp
  have hz_lam : z lam = r := by simp [z, div_self hlam_pos.ne']
  let d : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
  have hd_unit : d ∈ unitDirections 2 := by simp [d, mem_unitDirections_iff]
  have hi_max : IsMaxAbsCoord d 1 := fun j ↦ by fin_cases j <;> simp [d]
  set g := discreteGradient smoothHypotFun 0 d (onesVertex 2) z lam 1 1
  have hg_mem : g ∈ discreteGradientSetAll smoothHypotFun 0 lam :=
    discreteGradientSetParam_subset_discreteGradientSetAll hz_mem ⟨zero_lt_one, le_rfl⟩ 0 lam
      (mem_discreteGradientSetParam_of_generator hd_unit hi_max
        (onesVertex_mem_hypercubeVertices 2))
  have hg_cov := hinc 0 h0_ball lam hlam_mem hg_mem
  have hg_norm_le : ‖g‖ ≤ 2 / 5 := by
    rcases hg_cov with ⟨u, hu, b, hb, hub⟩; rw [← hub]
    rcases NonsmoothOptimization.mem_clarkeGradBall_iff.1 hu with ⟨w, hw, hwu⟩
    rw [clarkeGradSet_smoothHypotFun w, Set.mem_singleton_iff] at hwu; subst hwu
    rw [Metric.mem_closedBall, dist_zero_right] at hw hb
    have hinv_le : (smoothHypotFun w)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀
        (by rw [smoothHypotFun_def, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖w‖])
    have hinv_nn : 0 ≤ (smoothHypotFun w)⁻¹ :=
      inv_nonneg.2 (by rw [smoothHypotFun_def]; exact Real.sqrt_nonneg _)
    have hu_le : ‖(smoothHypotFun w)⁻¹ • w‖ ≤ 1 / 5 := by
      rw [norm_smul, Real.norm_of_nonneg hinv_nn]
      exact (mul_le_of_le_one_left (norm_nonneg w) hinv_le).trans hw
    linarith [norm_add_le ((smoothHypotFun w)⁻¹ • w) b]
  have hg0_gt : 1 / 2 < g 0 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    dsimp [g]; rw [discreteGradient_apply_of_ne smoothHypotFun 0 d (onesVertex 2) z lam 1 h01]
    have hp0 : dgEvalPoint 0 d (onesVertex 2) z lam 1 (0 : Fin 2).castSucc =
        WithLp.toLp 2 ![0, lam] := by ext m; fin_cases m <;> simp [d]
    have hp1 : dgEvalPoint 0 d (onesVertex 2) z lam 1 (0 : Fin 2).succ =
        WithLp.toLp 2 ![r, lam] := by
      ext m; fin_cases m <;> simp [dgEvalPoint_def, dgOffsetVec_apply, hz_lam, d]
    have hf0_le : smoothHypotFun (WithLp.toLp 2 ![0, lam]) ≤ lam + 1 := by
      rw [smoothHypotFun_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
        Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have hf1_ge : r ≤ smoothHypotFun (WithLp.toLp 2 ![r, lam]) := by
      rw [smoothHypotFun_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      exact (Real.le_sqrt hr_pos.le (by positivity)).2 (by nlinarith [sq_nonneg lam])
    have hden : z lam * (1 : ℝ) ^ ((0 : Fin 2).val + 1) * onesVertex 2 0 = r := by simp [hz_lam]
    rw [hp0, hp1, hden, lt_div_iff₀ hr_pos]
    have hr_def : r = 2 * lam + 4 := rfl; linarith
  have hg_gt : 1 / 2 < ‖g‖ :=
    hg0_gt.trans_le ((le_abs_self (g 0)).trans (abs_coord_le_norm g 0))
  linarith

/-! ### Finite-Sample Consistency, Total Approximation Error, and Clarke Limit -/

section SampledConsistency

variable {n : ℕ}

/-- Finite-sample inclusion: the convex hull of discrete gradients sampled at points
`y l ∈ closedBall x ε` belongs to `goldsteinDGSetParam f z ω ε x lam`. -/
theorem convexHull_sampledDG_subset_goldsteinDGSetParam {ι : Type*} {f : Euc n → ℝ} {z : ℝ → ℝ}
    {ω ε lam : ℝ} {x : Euc n} {y d e : ι → Euc n} {i : ι → Fin n}
    (hy : ∀ l, y l ∈ Metric.closedBall x ε) (hd : ∀ l, d l ∈ unitDirections n)
    (hi : ∀ l, IsMaxAbsCoord (d l) (i l)) (he : ∀ l, e l ∈ hypercubeVertices n) :
    convexHull ℝ (Set.range fun l ↦ discreteGradient f (y l) (d l) (e l) z lam ω (i l)) ⊆
      goldsteinDGSetParam f z ω ε x lam :=
  convexHull_mono fun _ ⟨l, hl⟩ ↦ hl ▸
    Set.mem_biUnion (hy l) (mem_discreteGradientSetParam_of_generator (hd l) (hi l) (he l))

/-- Finite-sample Goldstein consistency: if discrete gradients are sampled at points
`y l ∈ closedBall x ε` where `discreteGradientSetParam f z ω (y l) lam` lies within `δ` of
`clarkeGradSet f (y l)`, then their convex hull lies in
`goldsteinSubdiff f ε x + closedBall 0 δ`. -/
theorem convexHull_sampledDG_subset_goldsteinSubdiff_add_closedBall {ι : Type*} {f : Euc n → ℝ}
    {z : ℝ → ℝ} {ω ε lam δ : ℝ} {x : Euc n} {y d e : ι → Euc n} {i : ι → Fin n}
    (hy : ∀ l, y l ∈ Metric.closedBall x ε) (hd : ∀ l, d l ∈ unitDirections n)
    (hi : ∀ l, IsMaxAbsCoord (d l) (i l)) (he : ∀ l, e l ∈ hypercubeVertices n)
    (happrox : ∀ l, discreteGradientSetParam f z ω (y l) lam ⊆
      NonsmoothOptimization.clarkeGradSet f (y l) + Metric.closedBall 0 δ) :
    convexHull ℝ (Set.range fun l ↦ discreteGradient f (y l) (d l) (e l) z lam ω (i l)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δ := by
  refine convexHull_min ?_ ((convex_goldsteinSubdiff f ε x).add (convex_closedBall 0 δ))
  rintro g ⟨l, rfl⟩
  exact Set.add_subset_add_right (fun u hu ↦
    NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f ε x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨y l, hy l, hu⟩))
    (happrox l (mem_discreteGradientSetParam_of_generator (hd l) (hi l) (he l)))

/-- Total model error inclusion combining discretization error `δDisc` and sampling/modeling error
`δSamp` into `δBar = δDisc + δSamp` (parameterized discrete-gradient set). -/
theorem convexHull_subset_goldsteinSubdiff_add_totalError_param {f : Euc n → ℝ} {z : ℝ → ℝ}
    {ω ε lam δDisc δSamp : ℝ} {x : Euc n} {V : Set (Euc n)}
    (hdisc : goldsteinDGSetParam f z ω ε x lam ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δDisc)
    (hsamp : convexHull ℝ V ⊆ goldsteinDGSetParam f z ω ε x lam + Metric.closedBall 0 δSamp) :
    convexHull ℝ V ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 (δDisc + δSamp) :=
  hsamp.trans <| (Set.add_subset_add_right hdisc).trans <| (add_assoc _ _ _).subset.trans <|
    Set.add_subset_add_left (closedBall_add_closedBall_subset δDisc δSamp)

/-- Total model error inclusion combining discretization error `δDisc` and sampling/modeling error
`δSamp` into `δBar = δDisc + δSamp` (full discrete-gradient set). -/
theorem convexHull_subset_goldsteinSubdiff_add_totalError {f : Euc n → ℝ}
    {ε lam δDisc δSamp : ℝ} {x : Euc n} {V : Set (Euc n)}
    (hdisc : goldsteinDGSetAll f ε x lam ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δDisc)
    (hsamp : convexHull ℝ V ⊆ goldsteinDGSetAll f ε x lam + Metric.closedBall 0 δSamp) :
    convexHull ℝ V ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 (δDisc + δSamp) :=
  hsamp.trans <| (Set.add_subset_add_right hdisc).trans <| (add_assoc _ _ _).subset.trans <|
    Set.add_subset_add_left (closedBall_add_closedBall_subset δDisc δSamp)

/-- Goldstein stationarity residual bound: for every `v ∈ convexHull ℝ V` under total model error
`δBar`, `Metric.infDist 0 (goldsteinSubdiff f ε x) ≤ ‖v‖ + δBar`. -/
theorem infDist_zero_goldsteinSubdiff_le_add_error {f : Euc n → ℝ} {ε δBar : ℝ} {x v : Euc n}
    {V : Set (Euc n)}
    (hcov : convexHull ℝ V ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δBar)
    (hv : v ∈ convexHull ℝ V) :
    Metric.infDist 0 (NonsmoothOptimization.goldsteinSubdiff f ε x) ≤ ‖v‖ + δBar := by
  obtain ⟨w, hw, hwn⟩ := exists_norm_le_of_subset_add_closedBall hcov ⟨v, hv, le_rfl⟩
  exact (Metric.infDist_le_dist_of_mem hw).trans (by simpa [dist_zero_left] using hwn)

/-- Clarke stationarity of accumulation points along vanishing discrete-gradient Goldstein models:
if `x k → xStar`, `v k ∈ convexHull ℝ (V k)` with `‖v k‖ → 0`, `ε k → 0`, and `δBar k → 0`, then
`IsClarkeStationary f xStar`. -/
theorem isClarkeStationary_of_tendsto_dg_model {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x v : ℕ → Euc n} {V : ℕ → Set (Euc n)} {ε δBar : ℕ → ℝ} {xStar : Euc n}
    (hx : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hcov : ∀ k, convexHull ℝ (V k) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k) + Metric.closedBall 0 (δBar k))
    (hv : ∀ k, v k ∈ convexHull ℝ (V k))
    (hv_lim : Filter.Tendsto (fun k ↦ ‖v k‖) Filter.atTop (nhds 0))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δBar Filter.atTop (nhds 0)) :
    IsClarkeStationary f xStar := by
  rw [isClarkeStationary_iff]; by_contra h0_notMem
  obtain ⟨Λ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (NonsmoothOptimization.convex_clarkeGradSet f xStar)
    (NonsmoothOptimization.isClosed_clarkeGradSet f xStar) h0_notMem
  rw [map_zero] at hgt
  have hρ_exists : ∃ ρ > 0, ∀ y ∈ Metric.ball xStar ρ,
      ∀ g ∈ NonsmoothOptimization.clarkeGradSet f y, Λ g ≤ α / 2 := by
    by_contra hno; push Not at hno
    choose y hy_b g hg_mem hg_gt using fun k : ℕ ↦ hno ((k + 1 : ℝ)⁻¹) (by positivity)
    have hy_lim : Filter.Tendsto y Filter.atTop (nhds xStar) :=
      tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_ball.1 (hy_b k)).le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hy_bdd : Bornology.IsBounded (Set.range y) :=
      (Metric.isBounded_ball (x := xStar) (r := 1)).subset <| by
        rintro _ ⟨k, rfl⟩
        exact Metric.ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) (hy_b k)
    obtain ⟨M, -, hM⟩ := exists_norm_le_on_isBounded_clarkeGradSet hf hy_bdd
    obtain ⟨g₀, -, φ, hφ, hg_lim⟩ :=
      (isCompact_closedBall (0 : Euc n) M).tendsto_subseq fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hM (y k) ⟨k, rfl⟩ (g k) (hg_mem k)
    have hg₀_mem : g₀ ∈ NonsmoothOptimization.clarkeGradSet f xStar :=
      mem_clarkeGradSet_of_tendsto hf (hy_lim.comp hφ.tendsto_atTop) (fun k ↦ hg_mem (φ k)) hg_lim
    have hle : α / 2 ≤ Λ g₀ :=
      ge_of_tendsto ((Λ.continuous.tendsto g₀).comp hg_lim) (.of_forall fun k ↦ (hg_gt (φ k)).le)
    linarith [hlt g₀ hg₀_mem]
  obtain ⟨ρ, hρ, hball_le⟩ := hρ_exists
  choose w hw_mem hw_norm using fun k ↦
    exists_norm_le_of_subset_add_closedBall (hcov k) ⟨v k, hv k, le_rfl⟩
  have hw_zero : Filter.Tendsto w Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hw_norm
      (by simpa using hv_lim.add hδ)
  have hev : ∀ᶠ k in Filter.atTop, Λ (w k) ≤ α / 2 := by
    filter_upwards [hx.eventually (Metric.ball_mem_nhds xStar (half_pos hρ)),
      hε.eventually (Iio_mem_nhds (half_pos hρ))] with k hxk hεk
    have hsub : NonsmoothOptimization.goldsteinSubdiff f (ε k) (x k) ⊆ {u | Λ u ≤ α / 2} := by
      rw [NonsmoothOptimization.goldsteinSubdiff_def]
      refine closure_minimal (convexHull_min ?_ ((convex_Iic _).linear_preimage Λ.toLinearMap))
        (isClosed_Iic.preimage Λ.continuous)
      rintro g hg; rcases NonsmoothOptimization.mem_clarkeGradBall_iff.1 hg with ⟨y, hy, hgy⟩
      have hy_ball : y ∈ Metric.ball xStar ρ := Metric.mem_ball.2 <|
        (dist_triangle y (x k) xStar).trans_lt
          ((add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hy)
            hxk).trans ((add_lt_add_left hεk _).trans_eq (add_halves ρ)))
      exact hball_le y hy_ball g hgy
    exact hsub (hw_mem k)
  have hlim_le : Λ 0 ≤ α / 2 := le_of_tendsto ((Λ.continuous.tendsto 0).comp hw_zero) hev
  rw [map_zero] at hlim_le; linarith

end SampledConsistency

end Papers.arxiv_2606_29084
