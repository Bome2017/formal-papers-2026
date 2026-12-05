module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.GaussEquation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Graph Curvature, Coordinate Splitting, and Zero-Curvature Point Locus

This module formalizes three ingredients for Yuhang Liu's construction of a smooth nonnegatively
curved sphere whose zero-curvature point locus has Hausdorff dimension `1 / 2`:

1. The linear isometry equivalence `splitLastEquiv` splitting `ℝ^{m+1}` into `ℝ^m × ℝ` and the
   graph embedding `graphEmbed`.
2. The zero-curvature point locus `zeroCurvatureLocus` of a smooth Riemannian manifold and its
   invariance under local Riemannian isometries and Riemannian isometries.
3. The induced metric, upward unit normal, second fundamental form, Euclidean Gauss equation for
   the sectional curvature of a smooth graph `x ↦ (x, G(x))`, and the Hessian sign criteria for
   nonnegative, strictly positive, and vanishing sectional curvature.

All results are proved under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TopologicalSpace Topology
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2609_27898

/-! ### Part 1: Coordinate Splitting `splitLastEquiv` and `graphEmbed` -/

section CoordinateSplitting

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into its first `m`
coordinates and its last coordinate in `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`. -/
def splitLastEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc), p (Fin.last m))
  invFun q := WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ (WithLp.ofLp q).1 i) (WithLp.ofLp q).2)
  map_add' p q := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      simp
    · simp
  map_smul' c p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      simp
    · simp
  left_inv p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  right_inv q := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      simp
    · simp
  norm_map' p := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc), p (Fin.last m))‖ = ‖p‖
    have hsq :
        ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc), p (Fin.last m))‖ ^ 2 =
          ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 :
        0 ≤ ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ p i.castSucc), p (Fin.last m))‖ :=
      norm_nonneg _
    have h2 : 0 ≤ ‖p‖ := norm_nonneg _
    nlinarith

/-- First-component coordinate evaluation of `splitLastEquiv`. -/
@[simp]
theorem splitLastEquiv_apply_fst {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (splitLastEquiv m p).fst i = p i.castSucc := by
  rfl

/-- Second-component evaluation of `splitLastEquiv`. -/
@[simp]
theorem splitLastEquiv_apply_snd {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitLastEquiv m p).snd = p (Fin.last m) := by
  rfl

/-- Cast-successor coordinate of `(splitLastEquiv m).symm`. -/
@[simp]
theorem splitLastEquiv_symm_castSucc {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) (i : Fin m) :
    (splitLastEquiv m).symm (WithLp.toLp 2 (x, z)) i.castSucc = x i := by
  change Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ x j) z i.castSucc = x i
  simp

/-- Last coordinate of `(splitLastEquiv m).symm`. -/
@[simp]
theorem splitLastEquiv_symm_last {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    (splitLastEquiv m).symm (WithLp.toLp 2 (x, z)) (Fin.last m) = z := by
  change Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ x j) z (Fin.last m) = z
  simp

/-- Inner product formula for `(splitLastEquiv m).symm`. -/
theorem inner_splitLastEquiv_symm {m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : ℝ) :
    inner ℝ ((splitLastEquiv m).symm (WithLp.toLp 2 (x₁, z₁)))
        ((splitLastEquiv m).symm (WithLp.toLp 2 (x₂, z₂))) =
      inner ℝ x₁ x₂ + z₁ * z₂ := by
  rw [(splitLastEquiv m).symm.inner_map_map, WithLp.prod_inner_apply]
  simp [mul_comm]

/-- Squared norm formula for `(splitLastEquiv m).symm`. -/
theorem norm_sq_splitLastEquiv_symm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ‖(splitLastEquiv m).symm (WithLp.toLp 2 (x, z))‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_splitLastEquiv_symm, real_inner_self_eq_norm_sq, ← sq]

/-- Embed `(x, z) ∈ ℝ^m × ℝ` into `ℝ^{m+1}` via `(splitLastEquiv m).symm`. -/
def graphEmbed (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (splitLastEquiv m).symm (WithLp.toLp 2 (x, z))

/-- Unfolding identity for `graphEmbed`. -/
theorem graphEmbed_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    graphEmbed m x z = (splitLastEquiv m).symm (WithLp.toLp 2 (x, z)) := by
  rfl

/-- Applying `splitLastEquiv m` to `graphEmbed m x z` recovers `(x, z)`. -/
@[simp]
theorem splitLastEquiv_graphEmbed (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    splitLastEquiv m (graphEmbed m x z) = WithLp.toLp 2 (x, z) := by
  rw [graphEmbed_def, LinearIsometryEquiv.apply_symm_apply]

/-- Reassembling a point `p ∈ ℝ^{m+1}` from its `splitLastEquiv m` components recovers `p`. -/
theorem graphEmbed_splitLastEquiv {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) :
    graphEmbed m (splitLastEquiv m p).fst (splitLastEquiv m p).snd = p := by
  rw [graphEmbed_def]
  exact (splitLastEquiv m).symm_apply_apply p

/-- First `m` coordinates of `graphEmbed m x z`. -/
@[simp]
theorem graphEmbed_castSucc (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) (i : Fin m) :
    graphEmbed m x z i.castSucc = x i :=
  splitLastEquiv_symm_castSucc x z i

/-- Last coordinate of `graphEmbed m x z`. -/
@[simp]
theorem graphEmbed_last (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    graphEmbed m x z (Fin.last m) = z :=
  splitLastEquiv_symm_last x z

/-- Inner product of two graph-embedded vectors. -/
@[simp]
theorem inner_graphEmbed (m : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : ℝ) :
    inner ℝ (graphEmbed m x₁ z₁) (graphEmbed m x₂ z₂) = inner ℝ x₁ x₂ + z₁ * z₂ :=
  inner_splitLastEquiv_symm x₁ x₂ z₁ z₂

/-- Squared norm of a graph-embedded vector. -/
@[simp]
theorem norm_sq_graphEmbed (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ‖graphEmbed m x z‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 :=
  norm_sq_splitLastEquiv_symm x z

/-- `graphEmbed m` is injective in the pair `(x, z)`. -/
theorem graphEmbed_eq_iff {m : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin m)} {z₁ z₂ : ℝ} :
    graphEmbed m x₁ z₁ = graphEmbed m x₂ z₂ ↔ x₁ = x₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    have h' := congrArg (fun p ↦ WithLp.ofLp (splitLastEquiv m p)) h
    simpa [splitLastEquiv_graphEmbed] using h'
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `graphEmbed m` as a continuous linear map from `EuclideanSpace ℝ (Fin m) × ℝ`. -/
def graphEmbedCLM (m : ℕ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (splitLastEquiv m).symm.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).symm.toContinuousLinearMap

/-- Applying `graphEmbedCLM m` to `(x, z)` yields `graphEmbed m x z`. -/
@[simp]
theorem graphEmbedCLM_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    graphEmbedCLM m p = graphEmbed m p.1 p.2 := by
  rfl

end CoordinateSplitting

/-! ### Part 2: Zero-Curvature Point Locus -/

section ZeroCurvatureLocus

/-- The zero-curvature point locus of a smooth Riemannian manifold `M`: the set of points `p ∈ M`
admitting a tangent `2`-plane (spanned by linearly independent `u, v ∈ T_p M`) whose sectional
curvature vanishes. -/
def zeroCurvatureLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Set M :=
  { p : M | ∃ u v : TangentSpace I p, LinearIndependent ℝ ![u, v] ∧
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v = 0 }

/-- Unfolding identity for `zeroCurvatureLocus`. -/
theorem zeroCurvatureLocus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    zeroCurvatureLocus I (M := M) =
      { p : M | ∃ u v : TangentSpace I p, LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v = 0 } := by
  rfl

/-- Membership characterization for `zeroCurvatureLocus`. -/
@[simp]
theorem mem_zeroCurvatureLocus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    p ∈ zeroCurvatureLocus I (M := M) ↔
      ∃ u v : TangentSpace I p, LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v = 0 := by
  rfl

/-- Local Riemannian isometries preserve membership in `zeroCurvatureLocus`. -/
theorem IsLocalRiemannianIsometry.mem_zeroCurvatureLocus_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f) (x : M) :
    f x ∈ zeroCurvatureLocus J ↔ x ∈ zeroCurvatureLocus I := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have hli : ∀ u v : TangentSpace I x,
      LinearIndependent ℝ ![e u, e v] ↔ LinearIndependent ℝ ![u, v] := fun u v ↦ by
    have hcomp : e.toLinearEquiv ∘ ![u, v] = ![e u, e v] := by
      ext i
      fin_cases i <;> simp
    rw [← hcomp]
    exact e.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker e.toLinearEquiv)
  rw [Papers.arxiv_2609_27898.mem_zeroCurvatureLocus_iff J,
    Papers.arxiv_2609_27898.mem_zeroCurvatureLocus_iff I]
  constructor
  · rintro ⟨u', v', huv', hsec⟩
    obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    refine ⟨u, v, (hli u v).mp huv', ?_⟩
    rw [← hf.sectionalCurvature_mfderiv x u v, ← he u, ← he v]
    exact hsec
  · rintro ⟨u, v, huv, hsec⟩
    refine ⟨e u, e v, (hli u v).mpr huv, ?_⟩
    rw [he u, he v, hf.sectionalCurvature_mfderiv x u v]
    exact hsec

/-- Global Riemannian isometries preserve membership in `zeroCurvatureLocus`. -/
theorem RiemannianIsometry.mem_zeroCurvatureLocus_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : TauCeti.RiemannianIsometry I J M N) (x : M) :
    Φ x ∈ zeroCurvatureLocus J ↔ x ∈ zeroCurvatureLocus I :=
  IsLocalRiemannianIsometry.mem_zeroCurvatureLocus_iff (I := I) (J := J)
    Φ.isLocalRiemannianIsometry x

end ZeroCurvatureLocus

/-! ### Part 3: Graph Fundamental Forms and Euclidean Gauss Equation -/

section GraphCurvature

variable {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
  {G : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Graph parameterization `X(x) = (x, G(x))` on an open set `U ⊆ ℝ^m`. -/
def graphMap (U : Opens (EuclideanSpace ℝ (Fin m))) (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : U) : EuclideanSpace ℝ (Fin (m + 1)) :=
  graphEmbed m x.1 (G x.1)

/-- Unfolding identity for `graphMap`. -/
theorem graphMap_def (U : Opens (EuclideanSpace ℝ (Fin m))) (G : EuclideanSpace ℝ (Fin m) → ℝ) :
    graphMap U G = fun x : U ↦ graphEmbed m x.1 (G x.1) := by
  rfl

/-- Evaluation of `graphMap`. -/
@[simp]
theorem graphMap_apply (U : Opens (EuclideanSpace ℝ (Fin m)))
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (x : U) :
    graphMap U G x = graphEmbed m x.1 (G x.1) := by
  rfl

/-- Smoothness of the ambient map `x ↦ (x, G(x))` on `U`. -/
private lemma contDiffOn_graphAmbient (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ graphEmbed m x (G x)) U := by
  have h : (fun x : EuclideanSpace ℝ (Fin m) ↦ graphEmbed m x (G x)) =
      fun x ↦ graphEmbedCLM m (x, G x) :=
    rfl
  rw [h]
  exact (graphEmbedCLM m).contDiff.comp_contDiffOn (contDiffOn_id.prodMk hG)

/-- The graph map `X : U → ℝ^{m+1}` is smooth when `G` is smooth on `U`. -/
theorem contMDiff_graphMap (hG : ContDiffOn ℝ ∞ G U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (graphMap U G) := by
  intro x
  have hdiff : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) ↦ graphEmbed m y (G y)) x.1 :=
    (contDiffOn_graphAmbient hG).contDiffAt (U.isOpen.mem_nhds x.2)
  exact hdiff.contMDiffAt.comp x (contMDiff_subtype_val x)

/-- Fréchet derivative of `y ↦ (y, G(y))` at `x ∈ U`. -/
private lemma hasFDerivAt_graphAmbient (hG : ContDiffOn ℝ ∞ G U) (x : U) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ graphEmbed m y (G y))
      ((graphEmbedCLM m).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ G x.1))) x.1 := by
  have hGdiff : DifferentiableAt ℝ G x.1 :=
    (hG.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  exact (graphEmbedCLM m).hasFDerivAt.comp x.1 ((hasFDerivAt_id x.1).prodMk hGdiff.hasFDerivAt)

/-- Differential of the graph map: `dX_x(v) = (v, dG_x(v))`. -/
theorem mvfderiv_graphMap (hG : ContDiffOn ℝ ∞ G U) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMap U G) x v =
      graphEmbed m v (fderiv ℝ G x.1 v) := by
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ graphEmbed m y (G y)
  have hcomp : graphMap U G = F ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin m)) := rfl
  have hF : HasFDerivAt F
      ((graphEmbedCLM m).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ G x.1))) x.1 :=
    hasFDerivAt_graphAmbient hG x
  rw [hcomp, TauCeti.mvfderiv_comp_hasFDerivAt hF
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero (x := x)) v,
    TauCeti.Manifold.mvfderiv_subtype_val_apply]
  rfl

/-- The differential of `graphMap U G` is injective at every point `x : U`. -/
theorem injective_mvfderiv_graphMap (hG : ContDiffOn ℝ ∞ G U) (x : U) :
    Function.Injective (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMap U G) x) := by
  intro v w h
  rw [mvfderiv_graphMap hG, mvfderiv_graphMap hG] at h
  exact (graphEmbed_eq_iff.mp h).1

/-- The induced Riemannian metric (first fundamental form) on the graph domain `U`. -/
def graphMetric (U : Opens (EuclideanSpace ℝ (Fin m))) (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (hG : ContDiffOn ℝ ∞ G U) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (graphMap U G)
    (by simpa using contMDiff_graphMap hG) (injective_mvfderiv_graphMap hG)

/-- The domain `U` equipped with the induced graph metric is Hausdorff. -/
instance instT2SpaceWithMetricGraphMetric (U : Opens (EuclideanSpace ℝ (Fin m)))
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (hG : ContDiffOn ℝ ∞ G U) :
    T2Space (TauCeti.WithMetric (graphMetric U G hG)) :=
  (TauCeti.WithMetric.homeomorph (graphMetric U G hG)).symm.t2Space

/-- The graph immersion viewed as a map out of `WithMetric (graphMetric U G hG)`. -/
def graphMapWithMetric (hG : ContDiffOn ℝ ∞ G U) :
    TauCeti.WithMetric (graphMetric U G hG) → EuclideanSpace ℝ (Fin (m + 1)) :=
  graphMap U G ∘ TauCeti.WithMetric.ofWithMetric

/-- Unfolding identity for `graphMapWithMetric`. -/
theorem graphMapWithMetric_def (hG : ContDiffOn ℝ ∞ G U) :
    graphMapWithMetric hG = graphMap U G ∘ TauCeti.WithMetric.ofWithMetric := by
  rfl

/-- Evaluation of `graphMapWithMetric`. -/
@[simp]
theorem graphMapWithMetric_apply (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG)) :
    graphMapWithMetric hG x = graphEmbed m x.ofWithMetric.1 (G x.ofWithMetric.1) := by
  rfl

/-- Differential of `graphMapWithMetric`. -/
theorem mvfderiv_graphMapWithMetric (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x v =
      graphEmbed m v (fderiv ℝ G x.ofWithMetric.1 v) := by
  rw [graphMapWithMetric_def, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact mvfderiv_graphMap hG x.ofWithMetric v

/-- First fundamental form on `U`: `I(v, w) = ⟪v, w⟫ + dG(v) dG(w)`. -/
theorem graphMetric_inner (hG : ContDiffOn ℝ ∞ G U) (x : U)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (graphMetric U G hG).inner x v w =
      inner ℝ v w + fderiv ℝ G x.1 v * fderiv ℝ G x.1 w := by
  let v' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x := v
  let w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x := w
  change (TauCeti.inducedRiemannianMetric (n := ∞) (graphMap U G) _ _).inner x v' w' = _
  rw [TauCeti.inducedRiemannianMetric_inner, mvfderiv_graphMap hG, mvfderiv_graphMap hG]
  exact inner_graphEmbed m v w (fderiv ℝ G x.1 v) (fderiv ℝ G x.1 w)

/-- First fundamental form on `WithMetric (graphMetric U G hG)`. -/
theorem inner_withMetric_graphMetric (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    inner ℝ v w =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ v w +
        fderiv ℝ G x.ofWithMetric.1 v * fderiv ℝ G x.ofWithMetric.1 w := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact graphMetric_inner hG x.ofWithMetric v w

/-- `graphMapWithMetric hG` is a smooth isometric immersion into `ℝ^{m+1}`. -/
theorem isIsometricImmersion_graphMapWithMetric (hG : ContDiffOn ℝ ∞ G U) :
    TauCeti.IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (graphMapWithMetric hG) := by
  rw [TauCeti.isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨(contMDiff_graphMap hG).comp TauCeti.WithMetric.contMDiff_ofWithMetric, fun x v w ↦ ?_⟩
  rw [TauCeti.inner_mfderiv_eq_inner_mvfderiv, mvfderiv_graphMapWithMetric hG,
    mvfderiv_graphMapWithMetric hG, inner_withMetric_graphMetric hG]
  exact inner_graphEmbed m v w (fderiv ℝ G x.ofWithMetric.1 v) (fderiv ℝ G x.ofWithMetric.1 w)

/-- Euclidean gradient `∇G(x)` via the Riesz dual isomorphism. -/
def graphGrad (G : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ G x)

/-- Unfolding identity for `graphGrad`. -/
theorem graphGrad_def (G : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    graphGrad G x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ G x) := by
  rfl

/-- Defining property of `graphGrad`: `⟪∇G(x), v⟫ = dG_x(v)`. -/
@[simp]
theorem inner_graphGrad_left (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (graphGrad G x) v = fderiv ℝ G x v := by
  rw [graphGrad_def]
  exact InnerProductSpace.toDual_symm_apply

/-- Symmetry form of the defining property of `graphGrad`: `⟪v, ∇G(x)⟫ = dG_x(v)`. -/
@[simp]
theorem inner_graphGrad_right (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ v (graphGrad G x) = fderiv ℝ G x v := by
  rw [real_inner_comm, inner_graphGrad_left]

/-- Upward unit normal vector `ν(x) = (-∇G(x), 1) / √(1 + ‖∇G(x)‖²)` to the graph of `G`. -/
def graphUnitNormal (G : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.sqrt (1 + ‖graphGrad G x‖ ^ 2))⁻¹ • graphEmbed m (-graphGrad G x) 1

/-- Unfolding identity for `graphUnitNormal`. -/
theorem graphUnitNormal_def (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    graphUnitNormal G x =
      (Real.sqrt (1 + ‖graphGrad G x‖ ^ 2))⁻¹ • graphEmbed m (-graphGrad G x) 1 := by
  rfl

/-- The upward normal `graphUnitNormal G x` has unit Euclidean norm. -/
@[simp]
theorem norm_graphUnitNormal (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖graphUnitNormal G x‖ = 1 := by
  have hpos : 0 < 1 + ‖graphGrad G x‖ ^ 2 := by positivity
  have hnorm_emb : ‖graphEmbed m (-graphGrad G x) 1‖ = Real.sqrt (1 + ‖graphGrad G x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_graphEmbed, norm_neg, one_pow, add_comm]
  rw [graphUnitNormal_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),
    hnorm_emb, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

/-- The upward normal `graphUnitNormal G x` has unit inner product with itself. -/
theorem inner_graphUnitNormal_self (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (graphUnitNormal G x) (graphUnitNormal G x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_graphUnitNormal, one_pow]

/-- The upward normal `graphUnitNormal G x` is orthogonal to the tangent space of the graph. -/
theorem graphUnitNormal_mem_orthogonal_range (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG)) :
    graphUnitNormal G x.ofWithMetric.1 ∈
      (LinearMap.range
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  let w' : EuclideanSpace ℝ (Fin m) := w
  change inner ℝ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x w)
    (graphUnitNormal G x.ofWithMetric.1) = 0
  rw [mvfderiv_graphMapWithMetric hG, graphUnitNormal_def, inner_smul_right]
  have hinner :
      inner ℝ (graphEmbed m w' (fderiv ℝ G x.ofWithMetric.1 w'))
          (graphEmbed m (-graphGrad G x.ofWithMetric.1) 1) = 0 := by
    rw [inner_graphEmbed, inner_neg_right, inner_graphGrad_right, mul_one, neg_add_cancel]
  change (Real.sqrt (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2))⁻¹ *
      inner ℝ (graphEmbed m w' (fderiv ℝ G x.ofWithMetric.1 w'))
        (graphEmbed m (-graphGrad G x.ofWithMetric.1) 1) = 0
  rw [hinner, mul_zero]

/-- A constant coordinate vector field on `WithMetric (graphMetric U G hG)` is differentiable. -/
private lemma mdifferentiableAt_const_section (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG)) (v : EuclideanSpace ℝ (Fin m)) :
    let V : Π y : TauCeti.WithMetric (graphMetric U G hG),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y := fun _ ↦ v
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)).tangent
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin m)) y (V y)) x := by
  intro V
  rw [mdifferentiableAt_section]
  have heq :
      (fun y : TauCeti.WithMetric (graphMetric U G hG) ↦
        (trivializationAt (EuclideanSpace ℝ (Fin m))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x ⟨y, V y⟩).2) =ᶠ[𝓝 x]
      fun _ ↦ v := by
    have htriv : ∀ᶠ y : U in 𝓝 x.ofWithMetric,
        (trivializationAt (EuclideanSpace ℝ (Fin m))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x.ofWithMetric ⟨y, v⟩).2 = v := by
      filter_upwards [
        (trivializationAt (EuclideanSpace ℝ (Fin m))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x.ofWithMetric).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x.ofWithMetric),
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x.ofWithMetric] with y hy hsymm
      let e := trivializationAt (EuclideanSpace ℝ (Fin m))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x.ofWithMetric
      have hsymm_v := hsymm v
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hsymm_v
      have hamb :
          (trivializationAt (EuclideanSpace ℝ (Fin m))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
              x.ofWithMetric.1).symmL ℝ y.1 v = v := by
        simp
        rfl
      rw [hamb] at hsymm_v
      have hsymm_eq : e.symm y v = v := (e.symmL_apply hy v).symm.trans hsymm_v
      have hpair : e ⟨y, v⟩ = (y, v) := by
        conv_lhs => rw [← hsymm_eq]
        rw [e.mk_symm hy v, e.apply_symm_apply (e.mem_target.mpr hy)]
      exact congrArg Prod.snd hpair
    filter_upwards [TauCeti.WithMetric.continuous_ofWithMetric.continuousAt.eventually htriv]
      with y hy
    rw [TauCeti.WithMetric.trivializationAt_apply_snd]
    exact hy
  exact mdifferentiableAt_const.congr_of_eventuallyEq heq

/-- Second fundamental form of a smooth graph:
`II_x(u, v) = (D²G_x(u, v) / √(1 + ‖∇G(x)‖²)) • ν(x)`. -/
theorem secondFundamentalForm_graphMapWithMetric (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    TauCeti.Manifold.secondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (graphMapWithMetric hG) x u v =
      (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v /
        Real.sqrt (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2)) •
        graphUnitNormal G x.ofWithMetric.1 := by
  let v₀ : EuclideanSpace ℝ (Fin m) := v
  let V : Π y : TauCeti.WithMetric (graphMetric U G hG),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y := fun _ ↦ v₀
  have hV : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)).tangent
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin m)) y (V y)) x :=
    mdifferentiableAt_const_section hG x v₀
  have hf2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 2 (graphMapWithMetric hG) x :=
    ((isIsometricImmersion_graphMapWithMetric hG).contMDiff.of_le (by simp)) x
  rw [show v = V x from rfl,
    TauCeti.Manifold.secondFundamentalForm_eq_of_section
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hf2 hV u]
  let K := LinearMap.range
    (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x).toLinearMap
  let ν := graphUnitNormal G x.ofWithMetric.1
  have hν_mem : ν ∈ Kᗮ := graphUnitNormal_mem_orthogonal_range hG x
  have hν_inner : inner ℝ ν ν = 1 := inner_graphUnitNormal_self G x.ofWithMetric.1
  have hν_ne : ν ≠ 0 := by
    intro h0
    have := hν_inner
    rw [h0, inner_zero_left] at this
    norm_num at this
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hinj : Function.Injective
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x).toLinearMap := by
      intro a b hab
      have hab' : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x a =
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) x b := hab
      rw [mvfderiv_graphMapWithMetric hG, mvfderiv_graphMapWithMetric hG] at hab'
      exact (graphEmbed_eq_iff.mp hab').1
    have hK_dim : Module.finrank ℝ K = m := by
      rw [LinearMap.finrank_range_of_inj hinj]
      exact finrank_euclideanSpace_fin
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hK_dim] at hsum
    omega
  have horth_eq : ∀ z ∈ Kᗮ, z = inner ℝ ν z • ν := fun z hz ↦ by
    have htop : (ℝ ∙ (⟨ν, hν_mem⟩ : Kᗮ)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (by intro h; exact hν_ne (congrArg Subtype.val h)), hKorth_dim]
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (show (⟨z, hz⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
    have hzc : c • ν = z := congrArg Subtype.val hc
    rw [← hzc, inner_smul_right, hν_inner, mul_one]
  have hproj_eq : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), Kᗮ.starProjection z = inner ℝ ν z • ν :=
    fun z ↦ by
      have h1 := horth_eq _ (Submodule.starProjection_apply_mem Kᗮ z)
      rw [h1]
      congr 1
      conv_rhs => rw [← Submodule.starProjection_eq_self_iff.mpr hν_mem]
      exact (Submodule.inner_starProjection_left_eq_right Kᗮ ν z).symm
  rw [hproj_eq]
  -- Compute `mvfderiv I (fun y ↦ mvfderiv I (graphMapWithMetric hG) y (V y)) x u`.
  let baseMap : TauCeti.WithMetric (graphMetric U G hG) → EuclideanSpace ℝ (Fin m) :=
    (Subtype.val : U → EuclideanSpace ℝ (Fin m)) ∘ TauCeti.WithMetric.ofWithMetric
  have hfun : (fun y : TauCeti.WithMetric (graphMetric U G hG) ↦
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) y (V y)) =
      (fun y : EuclideanSpace ℝ (Fin m) ↦ graphEmbedCLM m (v₀, fderiv ℝ G y v₀)) ∘ baseMap := by
    funext y
    exact mvfderiv_graphMapWithMetric hG y (V y)
  have hG_c2 : ContDiffAt ℝ 2 G x.ofWithMetric.1 :=
    (hG.contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).of_le (by simp)
  have hdfG_diff : DifferentiableAt ℝ (fderiv ℝ G) x.ofWithMetric.1 :=
    (hG_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hcomp_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin m) ↦ graphEmbedCLM m (v₀, fderiv ℝ G y v₀))
      ((graphEmbedCLM m).comp
        ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
          ((ContinuousLinearMap.apply ℝ ℝ v₀).comp (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1))))
      (baseMap x) := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦ v₀)
        (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) x.ofWithMetric.1 :=
      hasFDerivAt_const _ _
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ G y v₀)
        ((ContinuousLinearMap.apply ℝ ℝ v₀).comp (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1))
        x.ofWithMetric.1 :=
      (ContinuousLinearMap.apply ℝ ℝ v₀).hasFDerivAt.comp x.ofWithMetric.1 hdfG_diff.hasFDerivAt
    exact (graphEmbedCLM m).hasFDerivAt.comp x.ofWithMetric.1 (h1.prodMk h2)
  have hbase_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) baseMap x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (n := 1)).mdifferentiableAt
      one_ne_zero).comp x (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  have hmvf : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (graphMapWithMetric hG) y (V y)) x u =
      graphEmbed m 0 (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v₀) := by
    rw [hfun, TauCeti.mvfderiv_comp_hasFDerivAt hcomp_fd hbase_md u]
    have hval : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) baseMap x u = u := by
      rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      exact TauCeti.Manifold.mvfderiv_subtype_val_apply x.ofWithMetric u
    rw [hval]
    rfl
  rw [hmvf]
  congr 1
  dsimp [ν]
  rw [graphUnitNormal_def, inner_smul_left, conj_trivial, inner_graphEmbed, inner_zero_right,
    zero_add, one_mul, div_eq_inv_mul]

/-- Scalar second fundamental form of a smooth graph:
`⟪II_x(u, v), ν(x)⟫ = D²G_x(u, v) / √(1 + ‖∇G(x)‖²)`. -/
theorem inner_secondFundamentalForm_graphUnitNormal (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    inner ℝ (TauCeti.Manifold.secondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (graphMapWithMetric hG) x u v) (graphUnitNormal G x.ofWithMetric.1) =
      fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v /
        Real.sqrt (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) := by
  rw [secondFundamentalForm_graphMapWithMetric hG, inner_smul_left, conj_trivial,
    inner_graphUnitNormal_self, mul_one]

/-- Euclidean Gauss equation for the sectional curvature of a smooth graph (Gram-determinant
form): `sec_g(u, v) = (D²G(u, u) D²G(v, v) - D²G(u, v)²) / ((1 + ‖∇G‖²) det Gram(u, v))`. -/
theorem sectionalCurvature_graphMapWithMetric (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (TauCeti.WithMetric (graphMetric U G hG))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u v =
      (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u *
          fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 v v -
        (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v) ^ 2) /
      ((1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) * (Matrix.gram ℝ ![u, v]).det) := by
  have hf3 : TauCeti.IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 3 (graphMapWithMetric hG) :=
    (isIsometricImmersion_graphMapWithMetric hG).of_le (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 v u =
      fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v :=
    (hG.contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) v u
  have hpos : 0 < 1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2 := by positivity
  have hs_sq : Real.sqrt (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) ^ 2 =
      1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2 :=
    Real.sq_sqrt hpos.le
  rw [sectionalCurvature_apply,
    TauCeti.Manifold.inner_curvatureTensor_eq_secondFundamentalForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hf3 x u v v u,
    secondFundamentalForm_graphMapWithMetric hG x v v,
    secondFundamentalForm_graphMapWithMetric hG x u u,
    secondFundamentalForm_graphMapWithMetric hG x u v,
    secondFundamentalForm_graphMapWithMetric hG x v u, hsymm]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_graphUnitNormal_self, mul_one]
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sub_div, hs_sq, div_div]
  ring

/-- Euclidean Gauss equation for the sectional curvature of a smooth graph with the Gram
determinant expanded as `I(u, u) I(v, v) - I(u, v)²`. -/
theorem sectionalCurvature_graphMapWithMetric_eq_inner (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (TauCeti.WithMetric (graphMetric U G hG))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u v =
      (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u *
          fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 v v -
        (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v) ^ 2) /
      ((1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) *
        (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)) := by
  rw [sectionalCurvature_graphMapWithMetric hG, Matrix.real_det_gram_fin_two]

/-- Cauchy–Schwarz inequality for a symmetric positive semidefinite Hessian. -/
private lemma hessian_sq_le_mul_of_psd (hG : ContDiffOn ℝ ∞ G U) (x : U)
    (hpsd : ∀ w : EuclideanSpace ℝ (Fin m), 0 ≤ fderiv ℝ (fderiv ℝ G) x.1 w w)
    (u v : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ (fderiv ℝ G) x.1 u v) ^ 2 ≤
      fderiv ℝ (fderiv ℝ G) x.1 u u * fderiv ℝ (fderiv ℝ G) x.1 v v := by
  let H := fderiv ℝ (fderiv ℝ G) x.1
  have hsymm : ∀ a b, H b a = H a b := fun a b ↦
    (hG.contDiffAt (U.isOpen.mem_nhds x.2)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) b a
  have hpoly (t : ℝ) : 0 ≤ H u u + 2 * t * H u v + t ^ 2 * H v v := by
    have h0 := hpsd (u + t • v)
    have hexp : H (u + t • v) (u + t • v) = H u u + 2 * t * H u v + t ^ 2 * H v v := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hsymm v u]
      ring
    linarith
  by_cases hvv : H v v = 0
  · have huv0 : H u v = 0 := by
      by_contra hne
      have h2 : 2 * H u v ≠ 0 := mul_ne_zero two_ne_zero hne
      have hlin := hpoly (-(H u u + 1) / (2 * H u v))
      rw [hvv, mul_zero, add_zero] at hlin
      have hval : H u u + 2 * (-(H u u + 1) / (2 * H u v)) * H u v = -1 := by
        field_simp [h2]
        ring
      linarith
    rw [show fderiv ℝ (fderiv ℝ G) x.1 u v = 0 from huv0,
      show fderiv ℝ (fderiv ℝ G) x.1 v v = 0 from hvv]
    norm_num
  · have hvv_pos : 0 < H v v := lt_of_le_of_ne (hpsd v) (Ne.symm hvv)
    have hmul := mul_nonneg hvv_pos.le (hpoly (-(H u v) / H v v))
    have hval : H v v * (H u u + 2 * (-(H u v) / H v v) * H u v +
        (-(H u v) / H v v) ^ 2 * H v v) = H u u * H v v - H u v ^ 2 := by
      field_simp [hvv_pos.ne']
      ring
    linarith

/-- Strict Cauchy–Schwarz inequality for a symmetric positive definite Hessian on linearly
independent vectors. -/
private lemma hessian_sq_lt_mul_of_posDef (hG : ContDiffOn ℝ ∞ G U) (x : U)
    (hpd : ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x.1 w w)
    {u v : EuclideanSpace ℝ (Fin m)} (huv : LinearIndependent ℝ ![u, v]) :
    (fderiv ℝ (fderiv ℝ G) x.1 u v) ^ 2 <
      fderiv ℝ (fderiv ℝ G) x.1 u u * fderiv ℝ (fderiv ℝ G) x.1 v v := by
  let H := fderiv ℝ (fderiv ℝ G) x.1
  have hsymm : ∀ a b, H b a = H a b := fun a b ↦
    (hG.contDiffAt (U.isOpen.mem_nhds x.2)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) b a
  have hv_ne : v ≠ 0 := by simpa using huv.ne_zero (1 : Fin 2)
  have hvv_pos : 0 < H v v := hpd v hv_ne
  let t : ℝ := -(H u v) / H v v
  have hw_ne : u + t • v ≠ 0 := by
    intro h0
    have hcomb := Fintype.linearIndependent_iff.mp huv ![1, t]
    have hsum : ∑ i : Fin 2, (![1, t] i) • (![u, v] i) = 0 := by
      simpa [Fin.sum_univ_two] using h0
    have h1 := hcomb hsum 0
    norm_num at h1
  have hw_pos : 0 < H (u + t • v) (u + t • v) := hpd _ hw_ne
  have hexp : H (u + t • v) (u + t • v) = H u u + 2 * t * H u v + t ^ 2 * H v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hsymm v u]
    ring
  have hmul : 0 < H v v * (H u u + 2 * t * H u v + t ^ 2 * H v v) :=
    mul_pos hvv_pos (hexp ▸ hw_pos)
  have hval : H v v * (H u u + 2 * t * H u v + t ^ 2 * H v v) = H u u * H v v - H u v ^ 2 := by
    dsimp [t]
    field_simp [hvv_pos.ne']
    ring
  linarith

/-- If `D²G` is positive semidefinite at `x`, then every `2`-plane at `x` has nonnegative
sectional curvature. -/
theorem sectionalCurvature_graph_nonneg_of_hessian_psd (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (hpsd : ∀ w : EuclideanSpace ℝ (Fin m),
      0 ≤ fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 w w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)
    (huv : LinearIndependent ℝ ![u, v]) :
    0 ≤ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (TauCeti.WithMetric (graphMetric U G hG))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u v := by
  rw [sectionalCurvature_graphMapWithMetric hG]
  have hnum : 0 ≤ fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u *
      fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 v v -
      (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v) ^ 2 :=
    sub_nonneg.mpr (hessian_sq_le_mul_of_psd hG x.ofWithMetric hpsd u v)
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  have hden : 0 < (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) * (Matrix.gram ℝ ![u, v]).det :=
    mul_pos (by positivity) hdet
  exact div_nonneg hnum hden.le

/-- If `D²G` is positive definite at `x`, then every `2`-plane at `x` has strictly positive
sectional curvature. -/
theorem sectionalCurvature_graph_pos_of_hessian_posDef (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (hpd : ∀ w : EuclideanSpace ℝ (Fin m),
      w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 w w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)
    (huv : LinearIndependent ℝ ![u, v]) :
    0 < (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (TauCeti.WithMetric (graphMetric U G hG))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u v := by
  rw [sectionalCurvature_graphMapWithMetric hG]
  have hnum : 0 < fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u *
      fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 v v -
      (fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v) ^ 2 :=
    sub_pos.mpr (hessian_sq_lt_mul_of_posDef hG x.ofWithMetric hpd huv)
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  have hden : 0 < (1 + ‖graphGrad G x.ofWithMetric.1‖ ^ 2) * (Matrix.gram ℝ ![u, v]).det :=
    mul_pos (by positivity) hdet
  exact div_pos hnum hden

/-- If `D²G(u, u) = 0` and `D²G(u, v) = 0`, then the sectional curvature of the `(u, v)`-plane
vanishes. -/
theorem sectionalCurvature_graph_eq_zero_of_hessian_null (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)
    (huu : fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u = 0)
    (huv : fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v = 0) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (TauCeti.WithMetric (graphMetric U G hG))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u v = 0 := by
  rw [sectionalCurvature_graphMapWithMetric hG, huu, huv]
  simp

/-- A point where `D²G` is positive definite does not lie in the zero-curvature point locus. -/
theorem not_mem_zeroCurvatureLocus_of_hessian_posDef (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (hpd : ∀ w : EuclideanSpace ℝ (Fin m),
      w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 w w) :
    x ∉ zeroCurvatureLocus 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) := by
  rintro ⟨u, v, huv, hzero⟩
  have hpos := sectionalCurvature_graph_pos_of_hessian_posDef hG x hpd u v huv
  linarith

/-- A point admitting linearly independent tangent vectors `u, v` with `D²G(u, u) = 0` and
`D²G(u, v) = 0` lies in the zero-curvature point locus. -/
theorem mem_zeroCurvatureLocus_of_hessian_null (hG : ContDiffOn ℝ ∞ G U)
    (x : TauCeti.WithMetric (graphMetric U G hG))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)
    (huv : LinearIndependent ℝ ![u, v])
    (huu : fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u u = 0)
    (huv0 : fderiv ℝ (fderiv ℝ G) x.ofWithMetric.1 u v = 0) :
    x ∈ zeroCurvatureLocus 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) :=
  ⟨u, v, huv, sectionalCurvature_graph_eq_zero_of_hessian_null hG x u v huu huv0⟩

end GraphCurvature

end Papers.arxiv_2609_27898

end
