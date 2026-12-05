module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Püschel, "Metric-Free Riemannian
   Optimization", arXiv:2606.09465v2, https://arxiv.org/abs/2606.09465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MetricGradient
public import PaperLib.Optimization.FirstOrder.RiemannianRetraction
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import PaperLib.Geometry.Metric.BusemannSpace
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Banach and Finsler Manifold Optimization Without a Riemannian Metric

Formalization of Section 5 ("Outlook: Optimization without Riemannian metric") of Jonas Püschel,
*Metric-Free Riemannian Optimization* (`arXiv:2606.09465v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_09465.cotangentDiffSection`, `VectorBackTransport`, `CotangentConnection`,
  `newtonOperator`, `BanachNewtonEq`, `mvfderiv_neg_of_banachNewtonEq`, and
  `banachNewtonEq_modelSpace_iff`: Banach-manifold Fermat stationarity, cotangent differential
  section, vector-back transports, cotangent connections, Newton equation, and descent.
* `Papers.arxiv_2606_09465.IsDescentDir`, `retractionLine`, `IsArmijoStep`, `IsGoldsteinStep`,
  `IsWeakCurvatureStep`, `IsStrongCurvatureStep`, `satisfiesWolfe_retractionLine_iff`,
  `exists_isStrongWolfeStep_of_bddBelow`, and `isDescentDir_of_banachNewtonEq`: metric-free
  search-direction and line-search compatibility on Banach manifolds.
* `Papers.arxiv_2606_09465.FinslerMetric`, `FinslerTangent`, `finslerGradient`,
  `isClosed_and_convex_finslerGradient`, `finslerGradient_nonempty_of_reflexive`,
  `existsUnique_mem_finslerGradient`, `FinslerMetric.ofRiemannian`, and
  `finslerGradient_ofRiemannian_eq_singleton_mgradient`: Finsler metrics, normed tangent fibers,
  Golomb–Tapia Finsler gradient, and Riemannian singleton reduction.
* `Papers.arxiv_2606_09465.IsFinslerSuffDescent`, `finslerAngleCosine`, `IsFinslerAngleDir`,
  `neg_mem_finslerGradient_search_conditions`, `finslerStepsAndRCG_of_mem_finslerGradient`,
  `finslerStepsAndRCG_ofRiemannian`, `finslerBB_ofRiemannian`,
  `ellFour_nonRiemannian_and_unique_finslerGradient`, `ellInfty_finslerGradient_not_subsingleton`,
  and `ellOne_finslerGradient_empty`: Finsler step-size and RCG formulas with `ℓ⁴`, `ℓ^∞`, `ℓ¹`
  witnesses.

## Source correspondence

* `arXiv:2606.09465v2`, Section 5.1.1: cotangent differential section, vector-back transports,
  connection map on `T*M`, and Banach cotangent Newton equation.
* Section 5.1.2: compatibility of descent, Armijo, Goldstein, weak/strong Wolfe curvature, and
  backtracking line search on Banach manifolds.
* Section 5.2.1 (Equations (31)–(32)): Golomb–Tapia metric gradient and Finsler gradient
  `grad_M f(x)`, closedness, convexity, reflexivity nonemptiness, strict convexity uniqueness,
  and Riemannian singleton reduction.
* Section 5.2.2: sufficient descent, angle condition, Polyak and Barzilai–Borwein step sizes, and
  Hestenes–Stiefel, Fletcher–Reeves (`finslerBetaFR`), Polak–Ribière–Polyak, Dai–Yuan
  (`finslerBetaDY`), and hybrid conjugate-gradient parameters on Finsler manifolds. In
  `arXiv:2606.09465v2`, Section 4.5 (Equations (27a)–(27c) and (29a)–(29c)) already prints the
  standard non-inverted Fletcher–Reeves and Dai–Yuan ratios; auxiliary inverted/previous-gradient
  variants (`finslerPrintedBetaFR`, `finslerPrintedBetaDY`) are also formalized for comparison
  with the inverted Fletcher–Reeves ratio in Section 3 (Algorithms 1–2).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_09465
open Bundle Filter Manifold Optimization Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

/-! ### 1. Banach Manifolds & Cotangent Newton Equation (Section 5.1.1) -/

section BanachNewton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Fermat stationarity: at any local extremum on a boundaryless Banach manifold, `mvfderiv = 0`. -/
theorem isLocalExtr_mvfderiv_eq_zero [I.Boundaryless] {f : M → ℝ} {x : M}
    (hf_extr : IsLocalExtr f x) (hf_diff : MDifferentiableAt I 𝓘(ℝ) f x) :
    mvfderiv I f x = 0 := by
  have hx := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have h0 : IsLocalExtr (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    (hx.symm ▸ hf_extr).comp_of_tendsto (continuousAt_extChartAt_symm x).tendsto
  have hc : IsLocalExtr (writtenInExtChartAt I 𝓘(ℝ) x f) (extChartAt I x x) := by
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using h0
  rw [hf_diff.mvfderiv, I.range_eq_univ, fderivWithin_univ]; exact hc.fderiv_eq_zero

variable (I) in
/-- Cotangent differential section `x ↦ (x, Df(x))` valued in `CotangentBundle I M`. -/
def cotangentDiffSection (f : M → ℝ) (x : M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) x (mvfderiv I f x)
/-- Basepoint projection of `cotangentDiffSection`. -/
@[simp, grind =] theorem cotangentDiffSection_proj (f : M → ℝ) (x : M) :
    (cotangentDiffSection I f x).proj = x := by rfl
/-- Fiber component of `cotangentDiffSection`. -/
@[simp, grind =] theorem cotangentDiffSection_snd (f : M → ℝ) (x : M) :
    (cotangentDiffSection I f x).2 = mvfderiv I f x := by rfl
/-- Vanishing of the fiber component of `cotangentDiffSection` characterizes critical points. -/
theorem cotangentDiffSection_eq_zero_iff (f : M → ℝ) (x : M) :
    (cotangentDiffSection I f x).2 = 0 ↔ mvfderiv I f x = 0 := by rfl
/-- Smoothness (`C¹`) of `cotangentDiffSection I f` for a `C²` map on a `C²` Banach manifold. -/
theorem contMDiff_cotangentDiffSection [IsManifold I 2 M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (cotangentDiffSection I f) := by
  let Ψ : M → CotangentBundle 𝓘(ℝ) ℝ := fun z ↦
    TotalSpace.mk' (ℝ →L[ℝ] ℝ) (f z) (ContinuousLinearMap.id ℝ ℝ)
  have hΨ : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1 Ψ := fun z ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨(hf.of_le (by norm_num)) z,
      (contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ ContinuousLinearMap.ext_ring ?_)⟩
    simp [Ψ, ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space]; rfl
  refine (CotangentBundle.contMDiff_mk_comp_mfderiv (I := I) (J := 𝓘(ℝ)) (g := id) (f := f)
    (fun _ ↦ rfl) hΨ contMDiff_id hf (by norm_num)).congr fun _ ↦
    CotangentBundle.ext rfl fun _ ↦ ?_
  simp [Ψ, cotangentDiffSection]; rfl

variable (I M) in
/-- A vector-back transport `T*_x M →L[ℝ] T*_y M` between cotangent fibers with identity at
`y = x`. -/
structure VectorBackTransport where
  /-- Linear cotangent transport map from the fiber over `x` to the fiber over `y`. -/
  transport : (y x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I y →L[ℝ] ℝ)
  /-- Transporting from `x` to `x` is the identity map. -/
  transport_self : ∀ x : M, transport x x = ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ)
/-- Self-transport identity for `VectorBackTransport`. -/
@[simp, grind =] theorem VectorBackTransport.transport_self_apply (V : VectorBackTransport I M)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : V.transport x x α = α := by
  rw [V.transport_self x, ContinuousLinearMap.id_apply]
/-- Model-space representation of pulling a cotangent bundle element `w` back to `T*_x M`. -/
def VectorBackTransport.backModel (V : VectorBackTransport I M) (x : M)
    (w : CotangentBundle I M) : E →L[ℝ] ℝ :=
  (V.transport x w.proj w.2) ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap
/-- Evaluation formula for `VectorBackTransport.backModel`. -/
@[simp, grind =] theorem VectorBackTransport.backModel_apply (V : VectorBackTransport I M)
    (x : M) (w : CotangentBundle I M) : V.backModel x w =
      (V.transport x w.proj w.2) ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap := by
  rfl

variable [IsManifold I 1 M]

variable (I M) in
/-- A connection map `Q` on the cotangent bundle `T*M` satisfying the vertical projection law. -/
@[ext] structure CotangentConnection where
  /-- Fiberwise continuous linear map `T_v(T*M) →L[ℝ] T*_{p(v)} M`. -/
  connectMap : (v : CotangentBundle I M) →
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) v →L[ℝ] (TangentSpace I v.proj →L[ℝ] ℝ)
  /-- On vertical tangent vectors `(0, η)`, `connectMap` recovers `η` in model coordinates. -/
  connect_vertical : ∀ (v : CotangentBundle I M) (η : E →L[ℝ] ℝ),
    connectMap v ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) v).symm (0, η)) =
      η ∘L (tangentSpaceCastModel I v.proj).toContinuousLinearMap
/-- Cotangent connection induced by differentiating a `VectorBackTransport`. -/
def CotangentConnection.ofVectorBackTransport (V : VectorBackTransport I M)
    (hdiff : ∀ v : CotangentBundle I M,
      MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) (V.backModel v.proj) v) :
    CotangentConnection I M where
  connectMap v :=
    (ContinuousLinearMap.precomp ℝ (tangentSpaceCastModel I v.proj).toContinuousLinearMap).comp
      (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (V.backModel v.proj) v)
  connect_vertical v η := by
    let x := v.proj; let p₀ : E →L[ℝ] ℝ := v.2
    let c : (E →L[ℝ] ℝ) → CotangentBundle I M := fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x p
    have hc : c p₀ = v := CotangentBundle.ext rfl fun _ ↦ rfl
    have hcomp : V.backModel x ∘ c = id := funext fun p ↦ ContinuousLinearMap.ext fun u ↦ by
      simp only [Function.comp_apply, VectorBackTransport.backModel_apply, c]
      let p' : TangentSpace I x →L[ℝ] ℝ := p
      change (V.transport x x p') ((tangentSpaceCastModel I x).symm u) = p u
      rw [V.transport_self_apply]; rfl
    have hmf := (hc ▸ hdiff v).hasMFDerivAt.comp p₀
      (CotangentBundle.hasMFDerivAt_mk (I := I) x
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).hasFDerivAt.hasMFDerivAt (x := p₀)))
    rw [hcomp] at hmf
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    congr 1; rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) (V.backModel x) v
      ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)) η) = η
    rw [← hc]
    exact DFunLike.congr_fun
      (hmf.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, E →L[ℝ] ℝ)) (x := p₀))) η
/-- The Banach-manifold Newton operator `Q_{Df(x)} ∘ D(Df)(x) : T_x M →L[ℝ] T*_x M`. -/
def newtonOperator (Q : CotangentConnection I M) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  (Q.connectMap (cotangentDiffSection I f x)).comp
    (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentDiffSection I f) x)
/-- Evaluation formula for `newtonOperator`. -/
@[simp, grind =] theorem newtonOperator_apply (Q : CotangentConnection I M) (f : M → ℝ) (x : M)
    (δx : TangentSpace I x) : newtonOperator Q f x δx = Q.connectMap (cotangentDiffSection I f x)
      (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentDiffSection I f) x δx) := by rfl
/-- The Banach-manifold cotangent Newton equation `Q_{Df(x)}(D²f(x)[δx]) + Df(x) = 0`. -/
def BanachNewtonEq (Q : CotangentConnection I M) (f : M → ℝ) (x : M) (δx : TangentSpace I x) :
    Prop := newtonOperator Q f x δx + mvfderiv I f x = 0
/-- Unfolding characterization of `BanachNewtonEq`. -/
@[simp, grind =] theorem banachNewtonEq_iff (Q : CotangentConnection I M) (f : M → ℝ) (x : M)
    (δx : TangentSpace I x) :
    BanachNewtonEq Q f x δx ↔ newtonOperator Q f x δx + mvfderiv I f x = 0 := by rfl
/-- Any solution `δx` of `BanachNewtonEq` with positive self-pairing satisfies `Df(x)[δx] < 0`. -/
theorem mvfderiv_neg_of_banachNewtonEq {Q : CotangentConnection I M} {f : M → ℝ} {x : M}
    {δx : TangentSpace I x} (hN : BanachNewtonEq Q f x δx)
    (hpos : 0 < newtonOperator Q f x δx δx) : mvfderiv I f x δx < 0 := by
  have heq : newtonOperator Q f x δx δx + mvfderiv I f x δx = 0 := by
    simpa only [add_apply, zero_apply] using congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ δx) hN
  linarith

end BanachNewton

section ModelSpaceNewton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- Canonical trivial vector-back transport on a normed model space `E`. -/
def VectorBackTransport.modelSpace : VectorBackTransport 𝓘(ℝ, E) E where
  transport y x := ContinuousLinearMap.precomp ℝ
    ((NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap ∘L
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap)
  transport_self _ := by ext α u; simp
/-- Evaluation formula for `VectorBackTransport.modelSpace`. -/
@[simp, grind =] theorem VectorBackTransport.modelSpace_apply (y x : E)
    (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (u : TangentSpace 𝓘(ℝ, E) y) :
    (VectorBackTransport.modelSpace E).transport y x α u =
      α ((NormedSpace.fromTangentSpace x).symm (NormedSpace.fromTangentSpace y u)) := by rfl
variable (E) in
/-- Canonical flat cotangent connection on a normed model space `E`. -/
def CotangentConnection.modelSpace : CotangentConnection 𝓘(ℝ, E) E where
  connectMap v :=
    (ContinuousLinearMap.precomp ℝ
      (NormedSpace.fromTangentSpace v.proj).toContinuousLinearMap).comp
      ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp
        (tangentSpaceCastModel (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v).toContinuousLinearMap)
  connect_vertical _ _ := by ext u; rfl
/-- Evaluation formula for `CotangentConnection.modelSpace`. -/
@[simp, grind =] theorem CotangentConnection.modelSpace_apply (v : CotangentBundle 𝓘(ℝ, E) E)
    (ξ : TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v) (u : TangentSpace 𝓘(ℝ, E) v.proj) :
    (CotangentConnection.modelSpace E).connectMap v ξ u =
      (tangentSpaceCastModel (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v ξ).2
        (NormedSpace.fromTangentSpace v.proj u) := by rfl
variable (E) in
/-- On `E`, `CotangentConnection.modelSpace E` equals the connection induced by
`VectorBackTransport.modelSpace E`. -/
theorem cotangentConnection_modelSpace_eq_ofVectorBackTransport :
    ∃ hdiff : ∀ v : CotangentBundle 𝓘(ℝ, E) E,
        MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ)
          ((VectorBackTransport.modelSpace E).backModel v.proj) v,
      CotangentConnection.modelSpace E =
        CotangentConnection.ofVectorBackTransport (VectorBackTransport.modelSpace E) hdiff := by
  have hmf (v : CotangentBundle 𝓘(ℝ, E) E) :
      HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ)
        ((VectorBackTransport.modelSpace E).backModel v.proj) v
        ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp
          (tangentSpaceCastModel (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v).toContinuousLinearMap) := by
    have hfn : ((VectorBackTransport.modelSpace E).backModel v.proj) =
        Prod.snd ∘ extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v := funext fun w ↦ by
      rw [Function.comp_apply, CotangentBundle.extChartAt_apply]
      ext u; simp [TangentBundle.symmL_model_space]; rfl
    refine ⟨hfn ▸ continuous_snd.continuousAt.comp (continuousAt_extChartAt v), ?_⟩
    have hwr : writtenInExtChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) v
        ((VectorBackTransport.modelSpace E).backModel v.proj) = Prod.snd := funext fun q ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [show q = (q.1, q.2) from rfl, CotangentBundle.extChartAt_symm_apply v q.2 (by simp)]
      ext u; simp [TangentBundle.continuousLinearMapAt_model_space]; rfl
    rw [hwr]; exact (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivWithinAt
  refine ⟨fun v ↦ (hmf v).mdifferentiableAt, ?_⟩; ext v ξ u
  change (tangentSpaceCastModel (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) v ξ).2
      (NormedSpace.fromTangentSpace v.proj u) =
    (mvfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      ((VectorBackTransport.modelSpace E).backModel v.proj) v ξ)
      (tangentSpaceCastModel 𝓘(ℝ, E) v.proj u)
  rw [mvfderiv_apply_eq_mfderiv_apply, (hmf v).mfderiv]; rfl

/-- On a normed space `E`, `BanachNewtonEq` with the flat cotangent connection reduces to
`D²f(x)[δx] + Df(x) = 0` in `E*`. -/
theorem banachNewtonEq_modelSpace_iff {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (δx : TangentSpace 𝓘(ℝ, E) x) :
    BanachNewtonEq (CotangentConnection.modelSpace E) f x δx ↔
      fderiv ℝ (fderiv ℝ f) x (NormedSpace.fromTangentSpace x δx) + fderiv ℝ f x = 0 := by
  let s := cotangentDiffSection 𝓘(ℝ, E) f
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs_snd (y : E) : (s y).2 = fderiv ℝ f y := ContinuousLinearMap.ext fun u ↦
    (TauCeti.mvfderiv_eq_fderiv_apply f y (u : TangentSpace 𝓘(ℝ, E) y)).trans rfl
  have hext (w : CotangentBundle 𝓘(ℝ, E) E) :
      extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (s x) w = (w.proj, w.2) := by
    rw [CotangentBundle.extChartAt_apply]
    exact Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ by
      simp [TangentBundle.symmL_model_space]; rfl)
  have hcont_s : ContinuousAt s x := by
    have hmem : (id x, fderiv ℝ f x) ∈
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (s x)).target := by
      have h0 := mem_extChartAt_target (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (s x)
      rwa [hext, hs_snd x] at h0
    refine (ContinuousAt.comp (f := fun y ↦ (id y, fderiv ℝ f y))
      (continuousAt_extChartAt_symm'' hmem)
      (continuousAt_id.prodMk hfd.continuousAt)).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply, id_eq]
    rw [CotangentBundle.extChartAt_symm_apply (s x) (fderiv ℝ f y) (by simp),
      TangentBundle.continuousLinearMapAt_model_space]
    exact CotangentBundle.ext rfl fun u ↦ (DFunLike.congr_fun (hs_snd y) u).symm
  have hwr_d : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) x s)
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fderiv ℝ f) x))
      (Set.range (𝓘(ℝ, E) : E → E)) (extChartAt 𝓘(ℝ, E) x x) := by
    have hwr : writtenInExtChartAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) x s =
        fun y : E ↦ (y, fderiv ℝ f y) := funext fun y ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id, hext,
        hs_snd]; rfl
    rw [hwr]; simpa only [modelWithCornersSelf_coe, Set.range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq] using
      (hasFDerivWithinAt_id x Set.univ).prodMk hfd.hasFDerivAt.hasFDerivWithinAt
  have hL : HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) s x
      ((tangentSpaceCastModel
          (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (s x)).symm.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fderiv ℝ f) x)).comp
          (NormedSpace.fromTangentSpace x).toContinuousLinearMap)) :=
    ⟨hcont_s, hwr_d.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)⟩
  have hnewt (u : TangentSpace 𝓘(ℝ, E) x) :
      (newtonOperator (CotangentConnection.modelSpace E) f x δx + mvfderiv 𝓘(ℝ, E) f x) u =
        (fderiv ℝ (fderiv ℝ f) x (NormedSpace.fromTangentSpace x δx) + fderiv ℝ f x)
          (NormedSpace.fromTangentSpace x u) := by
    have hc : (CotangentConnection.modelSpace E).connectMap (s x)
        (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) s x δx) u =
        fderiv ℝ (fderiv ℝ f) x (NormedSpace.fromTangentSpace x δx)
          (NormedSpace.fromTangentSpace x u) := by
      refine (CotangentConnection.modelSpace_apply (s x)
        (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) s x δx) u).trans ?_
      rw [hL.mfderiv]; rfl
    simp only [add_apply, newtonOperator_apply]
    exact congrArg₂ (· + ·) hc (TauCeti.mvfderiv_eq_fderiv_apply f x u)
  refine ⟨fun hN ↦ ?_, fun hE ↦ ?_⟩
  · ext v; have hv := congrArg (fun φ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦
      φ ((NormedSpace.fromTangentSpace x).symm v)) hN
    rwa [zero_apply, hnewt, ContinuousLinearEquiv.apply_symm_apply] at hv
  · ext u; rw [zero_apply, hnewt, hE, zero_apply]
/-- Concrete Newton-equation witness on `EuclideanSpace ℝ (Fin 2)` for `f u = (1 / 2) * ‖u‖ ^ 2`
at any `x ≠ 0`, verifying solvability and strict descent for `δx = -x`. -/
theorem euclideanFinTwo_newton_witness {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let δx : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm (-x)
    BanachNewtonEq (CotangentConnection.modelSpace E) f x δx ∧
      newtonOperator (CotangentConnection.modelSpace E) f x δx δx = ‖x‖ ^ 2 ∧
      0 < newtonOperator (CotangentConnection.modelSpace E) f x δx δx ∧
      mvfderiv 𝓘(ℝ, E) f x δx = -(‖x‖ ^ 2) ∧ mvfderiv 𝓘(ℝ, E) f x δx < 0 := by
  intro E f δx
  let D : E →L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap
  have hfd (u : E) : HasFDerivAt f (D u) u := by
    have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ u) u := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub 0 u
    exact (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [D, smul_apply]; rfl)
  have hN : BanachNewtonEq (CotangentConnection.modelSpace E) f x δx := by
    have hf_c2 : ContDiff ℝ 2 f :=
      (show f = fun u : E ↦ (1 / 2 : ℝ) * ⟪u, u⟫ from funext fun u ↦ by
        rw [real_inner_self_eq_norm_sq]) ▸
        contDiff_const.mul (contDiff_inner.comp (contDiff_id.prodMk contDiff_id))
    rw [banachNewtonEq_modelSpace_iff hf_c2.contDiffAt]
    change fderiv ℝ (fderiv ℝ f) x (-x) + fderiv ℝ f x = 0
    rw [show fderiv ℝ f = D from funext fun u ↦ (hfd u).fderiv,
      ContinuousLinearMap.fderiv, map_neg, neg_add_cancel]
  have heval : newtonOperator (CotangentConnection.modelSpace E) f x δx δx +
      mvfderiv 𝓘(ℝ, E) f x δx = 0 := by
    simpa only [add_apply, zero_apply] using
      congrArg (fun φ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ φ δx) hN
  have hmvf : mvfderiv 𝓘(ℝ, E) f x δx = -(‖x‖ ^ 2) := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, (hfd x).fderiv]
    change D x (-x) = -(‖x‖ ^ 2); rw [map_neg]; change -inner ℝ x x = -(‖x‖ ^ 2)
    rw [real_inner_self_eq_norm_sq]
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact ⟨hN, by linarith, by linarith, hmvf, mvfderiv_neg_of_banachNewtonEq hN (by linarith)⟩

end ModelSpaceNewton

/-! ### 2. Banach Manifold Optimization Compatibility (Section 5.1.2) -/

section BanachOptimization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Metric-free descent direction condition `Df(x)[d] < 0` on a Banach manifold. -/
def IsDescentDir (f : M → ℝ) (x : M) (d : TangentSpace I x) : Prop := mvfderiv I f x d < 0
/-- Unfolding characterization of `IsDescentDir`. -/
@[simp, grind =] theorem isDescentDir_iff (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    IsDescentDir I f x d ↔ mvfderiv I f x d < 0 := by rfl

variable [IsManifold I 1 M]

/-- One-dimensional pullback `t ↦ f (R x (t • d))` of `f` along a retraction ray. -/
def retractionLine (R : Retraction I M) (f : M → ℝ) (x : M) (d : TangentSpace I x) (t : ℝ) : ℝ :=
  f (R x (t • d))
/-- Evaluation formula for `retractionLine`. -/
@[simp, grind =] theorem retractionLine_apply (R : Retraction I M) (f : M → ℝ) (x : M)
    (d : TangentSpace I x) (t : ℝ) : retractionLine R f x d t = f (R x (t • d)) := by rfl
/-- Metric-free Armijo sufficient-decrease condition for positive step size `α > 0`. -/
def IsArmijoStep (R : Retraction I M) (f : M → ℝ) (x : M) (d : TangentSpace I x) (c₁ α : ℝ) :
    Prop := 0 < α ∧ f (R x (α • d)) ≤ f x + c₁ * α * mvfderiv I f x d
/-- Unfolding characterization of `IsArmijoStep`. -/
@[simp, grind =] theorem isArmijoStep_iff (R : Retraction I M) (f : M → ℝ) (x : M)
    (d : TangentSpace I x) (c₁ α : ℝ) : IsArmijoStep R f x d c₁ α ↔
      0 < α ∧ f (R x (α • d)) ≤ f x + c₁ * α * mvfderiv I f x d := by rfl
/-- Metric-free Goldstein lower-bound condition for positive step size `α > 0`. -/
def IsGoldsteinStep (R : Retraction I M) (f : M → ℝ) (x : M) (d : TangentSpace I x) (c₁ α : ℝ) :
    Prop := 0 < α ∧ f x + (1 - c₁) * α * mvfderiv I f x d ≤ f (R x (α • d))
/-- Unfolding characterization of `IsGoldsteinStep`. -/
@[simp, grind =] theorem isGoldsteinStep_iff (R : Retraction I M) (f : M → ℝ) (x : M)
    (d : TangentSpace I x) (c₁ α : ℝ) : IsGoldsteinStep R f x d c₁ α ↔
      0 < α ∧ f x + (1 - c₁) * α * mvfderiv I f x d ≤ f (R x (α • d)) := by rfl
/-- Metric-free weak Wolfe curvature condition along a vector transport `T`. -/
def IsWeakCurvatureStep {R : Retraction I M} (T : VectorTransport R) (f : M → ℝ) (x : M)
    (d : TangentSpace I x) (c₂ α : ℝ) : Prop :=
  c₂ * mvfderiv I f x d ≤ mvfderiv I f (R x (α • d)) (T x (α • d) d)
/-- Unfolding characterization of `IsWeakCurvatureStep`. -/
@[simp, grind =] theorem isWeakCurvatureStep_iff {R : Retraction I M} (T : VectorTransport R)
    (f : M → ℝ) (x : M) (d : TangentSpace I x) (c₂ α : ℝ) : IsWeakCurvatureStep T f x d c₂ α ↔
      c₂ * mvfderiv I f x d ≤ mvfderiv I f (R x (α • d)) (T x (α • d) d) := by rfl
/-- Metric-free strong Wolfe curvature condition along a vector transport `T`. -/
def IsStrongCurvatureStep {R : Retraction I M} (T : VectorTransport R) (f : M → ℝ) (x : M)
    (d : TangentSpace I x) (c₂ α : ℝ) : Prop :=
  |mvfderiv I f (R x (α • d)) (T x (α • d) d)| ≤ c₂ * |mvfderiv I f x d|
/-- Unfolding characterization of `IsStrongCurvatureStep`. -/
@[simp, grind =] theorem isStrongCurvatureStep_iff {R : Retraction I M} (T : VectorTransport R)
    (f : M → ℝ) (x : M) (d : TangentSpace I x) (c₂ α : ℝ) : IsStrongCurvatureStep T f x d c₂ α ↔
      |mvfderiv I f (R x (α • d)) (T x (α • d) d)| ≤ c₂ * |mvfderiv I f x d| := by rfl
/-- Equivalence between scalar `SatisfiesArmijo` on `retractionLine` and `IsArmijoStep`. -/
theorem satisfiesArmijo_retractionLine_iff (R : Retraction I M) {f : M → ℝ} {x : M}
    {d : TangentSpace I x} (hf : MDifferentiableAt I 𝓘(ℝ) f x) {c₁ α : ℝ} :
    SatisfiesArmijo (retractionLine R f x d) c₁ α ↔ IsArmijoStep R f x d c₁ α := by
  change SatisfiesArmijo (fun t : ℝ ↦ f (R x (t • d))) c₁ α ↔ _
  rw [satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_comp_retraction_line_zero R hf (d := d))]
  simp [R.apply_zero_eq x]
/-- Equivalence between scalar weak/strong Wolfe conditions on `retractionLine` and their
metric-free manifold counterparts under `R.diffTransport`. -/
theorem satisfiesWolfe_retractionLine_iff (R : Retraction I M) {f : M → ℝ} {x : M}
    {d : TangentSpace I x} {c₁ c₂ α : ℝ} (hf0 : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfα : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    (SatisfiesWeakWolfe (retractionLine R f x d) c₁ c₂ α ↔
        IsArmijoStep R f x d c₁ α ∧ IsWeakCurvatureStep R.diffTransport f x d c₂ α) ∧
      (SatisfiesStrongWolfe (retractionLine R f x d) c₁ c₂ α ↔
        IsArmijoStep R f x d c₁ α ∧ IsStrongCurvatureStep R.diffTransport f x d c₂ α) := by
  have h0 := hasDerivAt_comp_retraction_line_zero R hf0 (d := d)
  have hα := hasDerivAt_comp_retraction_line R hfα (t := α)
  refine ⟨?_, ?_⟩
  · change SatisfiesWeakWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔ _
    rw [satisfiesWeakWolfe_iff_of_hasDerivAt h0 hα]; simp [R.apply_zero_eq x, and_assoc]
  · change SatisfiesStrongWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔ _
    rw [satisfiesStrongWolfe_iff_of_hasDerivAt h0 hα]; simp [R.apply_zero_eq x, and_assoc]
/-- Any Armijo step along a descent direction strictly decreases the objective `f`. -/
theorem isArmijoStep_lt_of_descent (R : Retraction I M) {f : M → ℝ} {x : M}
    {d : TangentSpace I x} {c₁ α : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hc₁ : 0 < c₁) (hdesc : IsDescentDir I f x d) (harm : IsArmijoStep R f x d c₁ α) :
    f (R x (α • d)) < f x := by
  have hd0 : deriv (retractionLine R f x d) 0 < 0 := by
    rw [show retractionLine R f x d = fun t : ℝ ↦ f (R x (t • d)) from rfl,
      (hasDerivAt_comp_retraction_line_zero R hf (d := d)).deriv]; exact hdesc
  simpa [retractionLine_apply, R.apply_zero_eq x] using
    ((satisfiesArmijo_retractionLine_iff R hf).mpr harm).lt_zero hc₁ hd0
/-- Two-sided Goldstein–Armijo sandwich bounds and strict decrease for `0 < c₁ < 1 / 2`. -/
theorem isGoldsteinStep_armijo_bounds (R : Retraction I M) {f : M → ℝ} {x : M}
    {d : TangentSpace I x} {c₁ α : ℝ} (hc₁ : 0 < c₁) (hc₁_half : c₁ < 1 / 2)
    (hdesc : IsDescentDir I f x d) (harm : IsArmijoStep R f x d c₁ α)
    (hgold : IsGoldsteinStep R f x d c₁ α) :
    f x + (1 - c₁) * α * mvfderiv I f x d ≤ f (R x (α • d)) ∧
      f x + (1 - c₁) * α * mvfderiv I f x d < f x + c₁ * α * mvfderiv I f x d ∧
      f (R x (α • d)) < f x := by
  have hgap : (1 - 2 * c₁) * (α * mvfderiv I f x d) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg harm.1 hdesc)
  have hdiff : (1 - c₁) * α * mvfderiv I f x d - c₁ * α * mvfderiv I f x d =
      (1 - 2 * c₁) * (α * mvfderiv I f x d) := by ring
  have hprod := mul_neg_of_pos_of_neg (mul_pos hc₁ harm.1) hdesc
  exact ⟨hgold.2, by linarith, by linarith [harm.2]⟩
/-- Existence of a positive strong-Wolfe step on any Banach manifold whenever `f` is bounded below
along the forward retraction ray of a descent direction. -/
theorem exists_isStrongWolfeStep_of_bddBelow (R : Retraction I M) {f : M → ℝ} {x : M}
    {d : TangentSpace I x} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hbdd : BddBelow (retractionLine R f x d '' Set.Ici 0)) (hdesc : IsDescentDir I f x d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, IsArmijoStep R f x d c₁ α ∧ IsStrongCurvatureStep R.diffTransport f x d c₂ α := by
  have h0 : mvfderiv I f (R x ((0 : ℝ) • d)) (R.diffTransport x ((0 : ℝ) • d) d) < 0 := by
    rw [zero_smul, R.apply_zero_eq, R.diffTransport_zero]; exact hdesc
  obtain ⟨α, hα, hsw⟩ := exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow
    (fun t _ ↦ hasDerivAt_comp_retraction_line R (hf (R x (t • d)))) hbdd h0 hc₁ hc₁_lt hc₁₂
  exact ⟨α, hα, (satisfiesWolfe_retractionLine_iff R (hf x) (hf (R x (α • d)))).2.mp hsw⟩
/-- Every Banach-Newton direction with positive self-pairing is a descent direction and strictly
decreases `f` under any Armijo step. -/
theorem isDescentDir_of_banachNewtonEq (R : Retraction I M) {Q : CotangentConnection I M}
    {f : M → ℝ} {x : M} {δx : TangentSpace I x} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hN : BanachNewtonEq Q f x δx) (hpos : 0 < newtonOperator Q f x δx δx) :
    IsDescentDir I f x δx ∧
      ∀ {c₁ α : ℝ}, 0 < c₁ → IsArmijoStep R f x δx c₁ α → f (R x (α • δx)) < f x :=
  have hdesc := mvfderiv_neg_of_banachNewtonEq hN hpos
  ⟨hdesc, fun hc₁ harm ↦ isArmijoStep_lt_of_descent R hf hc₁ hdesc harm⟩

end BanachOptimization

/-! ### 3. Finsler Manifolds & Golomb–Tapia Finsler Gradient (Section 5.2.1) -/

section FinslerGradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A Finsler metric on `(M, I)`: a continuous family of norms on `TangentSpace I x` locally
equivalent to the model-space norm on `E`. -/
structure FinslerMetric where
  /-- Fiberwise norm on `TangentSpace I x`. -/
  fiberNorm : (x : M) → TangentSpace I x → ℝ
  /-- Nonnegativity of `fiberNorm`. -/
  nonneg : ∀ (x : M) (v : TangentSpace I x), 0 ≤ fiberNorm x v
  /-- Definiteness of `fiberNorm`. -/
  eq_zero : ∀ (x : M) (v : TangentSpace I x), fiberNorm x v = 0 → v = 0
  /-- Absolute homogeneity of `fiberNorm`. -/
  smul : ∀ (x : M) (c : ℝ) (v : TangentSpace I x), fiberNorm x (c • v) = |c| * fiberNorm x v
  /-- Subadditivity of `fiberNorm`. -/
  add_le : ∀ (x : M) (v w : TangentSpace I x), fiberNorm x (v + w) ≤ fiberNorm x v + fiberNorm x w
  /-- Lower equivalence factor comparing `fiberNorm` with the model norm. -/
  cLow : M → ℝ
  /-- Upper equivalence factor comparing `fiberNorm` with the model norm. -/
  cHigh : M → ℝ
  /-- Positivity of `cLow`. -/
  cLow_pos : ∀ x : M, 0 < cLow x
  /-- Positivity of `cHigh`. -/
  cHigh_pos : ∀ x : M, 0 < cHigh x
  /-- Lower norm-equivalence bound against `tangentSpaceCastModel I x`. -/
  le_fiberNorm : ∀ (x : M) (v), cLow x * ‖tangentSpaceCastModel I x v‖ ≤ fiberNorm x v
  /-- Upper norm-equivalence bound against `tangentSpaceCastModel I x`. -/
  fiberNorm_le : ∀ (x : M) (v), fiberNorm x v ≤ cHigh x * ‖tangentSpaceCastModel I x v‖
  /-- Continuity of the fiber norm on the total space `TangentBundle I M`. -/
  continuous : Continuous fun p : TangentBundle I M ↦ fiberNorm p.proj p.2

variable {I M}

/-- Nominal wrapper equipping `TangentSpace I x` with the norm `F.fiberNorm x`. -/
@[ext] structure FinslerTangent (F : FinslerMetric I M) (x : M) where
  /-- Underlying tangent vector in `TangentSpace I x`. -/
  toTangent : TangentSpace I x

namespace FinslerTangent
variable (F : FinslerMetric I M) (x : M)

/-- Zero vector in `FinslerTangent F x`. -/
instance instZero : Zero (FinslerTangent F x) := ⟨⟨0⟩⟩
/-- Vector addition in `FinslerTangent F x`. -/
instance instAdd : Add (FinslerTangent F x) := ⟨fun u v ↦ ⟨u.toTangent + v.toTangent⟩⟩
/-- Vector negation in `FinslerTangent F x`. -/
instance instNeg : Neg (FinslerTangent F x) := ⟨fun u ↦ ⟨-u.toTangent⟩⟩
/-- Vector subtraction in `FinslerTangent F x`. -/
instance instSub : Sub (FinslerTangent F x) := ⟨fun u v ↦ ⟨u.toTangent - v.toTangent⟩⟩
/-- Natural-number scalar multiplication in `FinslerTangent F x`. -/
instance instSMulNat : SMul ℕ (FinslerTangent F x) := ⟨fun n u ↦ ⟨n • u.toTangent⟩⟩
/-- Integer scalar multiplication in `FinslerTangent F x`. -/
instance instSMulInt : SMul ℤ (FinslerTangent F x) := ⟨fun z u ↦ ⟨z • u.toTangent⟩⟩
/-- Real scalar multiplication in `FinslerTangent F x`. -/
instance instSMulReal : SMul ℝ (FinslerTangent F x) := ⟨fun c u ↦ ⟨c • u.toTangent⟩⟩
/-- Fiberwise norm instance on `FinslerTangent F x` induced by `F.fiberNorm x`. -/
instance instNorm : Norm (FinslerTangent F x) := ⟨fun u ↦ F.fiberNorm x u.toTangent⟩
/-- Underlying tangent vector of `0`. -/
@[simp, grind =] theorem toTangent_zero : (0 : FinslerTangent F x).toTangent = 0 := by rfl
/-- Underlying tangent vector of a sum. -/
@[simp, grind =] theorem toTangent_add (u v : FinslerTangent F x) :
    (u + v).toTangent = u.toTangent + v.toTangent := by rfl
/-- Underlying tangent vector of a negation. -/
@[simp, grind =] theorem toTangent_neg (u : FinslerTangent F x) :
    (-u).toTangent = -u.toTangent := by rfl
/-- Underlying tangent vector of a difference. -/
@[simp, grind =] theorem toTangent_sub (u v : FinslerTangent F x) :
    (u - v).toTangent = u.toTangent - v.toTangent := by rfl
/-- Underlying tangent vector of a real scalar multiple. -/
@[simp, grind =] theorem toTangent_smul (c : ℝ) (u : FinslerTangent F x) :
    (c • u).toTangent = c • u.toTangent := by rfl
/-- The norm on `FinslerTangent F x` equals `F.fiberNorm x`. -/
@[simp, grind =] theorem norm_eq_fiberNorm (u : FinslerTangent F x) :
    ‖u‖ = F.fiberNorm x u.toTangent := by rfl
/-- Additive commutative group structure on `FinslerTangent F x`. -/
instance instAddCommGroup : AddCommGroup (FinslerTangent F x) :=
  Function.Injective.addCommGroup FinslerTangent.toTangent (fun _ _ h ↦ FinslerTangent.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real module structure on `FinslerTangent F x`. -/
instance instModule : Module ℝ (FinslerTangent F x) :=
  Function.Injective.module ℝ
    { toFun := FinslerTangent.toTangent, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FinslerTangent.ext h) (fun _ _ ↦ rfl)
/-- Normed additive commutative group structure on `FinslerTangent F x`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FinslerTangent F x) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ F.nonneg x u.toTangent
      norm_smul := fun c u ↦ (F.smul x c u.toTangent).trans (by rw [Real.norm_eq_abs]; rfl)
      norm_triangle := fun u v ↦ F.add_le x u.toTangent v.toTangent
      norm_eq_zero_iff := fun u ↦ ⟨fun h ↦ FinslerTangent.ext (F.eq_zero x u.toTangent h),
        by rintro rfl; simpa using F.smul x 0 (0 : TangentSpace I x)⟩ }
/-- Real normed-space structure on `FinslerTangent F x`. -/
instance instNormedSpace : NormedSpace ℝ (FinslerTangent F x) where
  norm_smul_le c u := (F.smul x c u.toTangent).le.trans_eq (by rw [Real.norm_eq_abs]; rfl)
/-- Continuous linear equivalence between `FinslerTangent F x` and the model Banach space `E`. -/
def equivModelSpace : FinslerTangent F x ≃L[ℝ] E :=
  let eLin : FinslerTangent F x ≃ₗ[ℝ] E :=
    { toFun := fun u ↦ tangentSpaceCastModel I x u.toTangent
      invFun := fun e ↦ ⟨(tangentSpaceCastModel I x).symm e⟩
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      left_inv := fun u ↦ FinslerTangent.ext ((tangentSpaceCastModel I x).symm_apply_apply _)
      right_inv := fun _ ↦ (tangentSpaceCastModel I x).apply_symm_apply _ }
  { eLin with
    continuous_toFun := AddMonoidHomClass.continuous_of_bound eLin (F.cLow x)⁻¹ fun u ↦ by
      rw [norm_eq_fiberNorm, inv_mul_eq_div, le_div_iff₀ (F.cLow_pos x), mul_comm]
      exact F.le_fiberNorm x u.toTangent
    continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm (F.cHigh x) fun e ↦ by
      simpa [eLin] using F.fiberNorm_le x ((tangentSpaceCastModel I x).symm e) }
/-- Evaluation formula for `FinslerTangent.equivModelSpace`. -/
@[simp, grind =] theorem equivModelSpace_apply (u : FinslerTangent F x) :
    equivModelSpace F x u = tangentSpaceCastModel I x u.toTangent := by rfl
/-- Continuous linear equivalence between `FinslerTangent F x` and `TangentSpace I x`. -/
def equivModel : FinslerTangent F x ≃L[ℝ] TangentSpace I x :=
  (equivModelSpace F x).trans (tangentSpaceCastModel I x).symm
/-- Evaluation formula for `FinslerTangent.equivModel`. -/
@[simp, grind =] theorem equivModel_apply (u : FinslerTangent F x) :
    equivModel F x u = u.toTangent := by rfl
/-- Completeness of `FinslerTangent F x` whenever the model space `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (FinslerTangent F x) :=
  (((equivModelSpace F x).antilipschitzWith.isUniformInducing
    (equivModelSpace F x).toContinuousLinearMap.uniformContinuous).completeSpace_congr
    (equivModelSpace F x).surjective).mpr inferInstance

end FinslerTangent

/-- Continuous linear functional on `FinslerTangent F x` induced by `mvfderiv I f x`. -/
def finslerDiff (F : FinslerMetric I M) (f : M → ℝ) (x : M) : StrongDual ℝ (FinslerTangent F x) :=
  (mvfderiv I f x).comp (FinslerTangent.equivModel F x).toContinuousLinearMap
/-- Evaluation formula for `finslerDiff`. -/
@[simp, grind =] theorem finslerDiff_apply (F : FinslerMetric I M) (f : M → ℝ) (x : M)
    (u : FinslerTangent F x) : finslerDiff F f x u = mvfderiv I f x u.toTangent := by rfl
/-- Dual operator norm `‖Df(x)‖_x` of `mvfderiv I f x` with respect to `F.fiberNorm x`. -/
def finslerDualNorm (F : FinslerMetric I M) (f : M → ℝ) (x : M) : ℝ := ‖finslerDiff F f x‖
/-- Unfolding formula for `finslerDualNorm`. -/
theorem finslerDualNorm_def (F : FinslerMetric I M) (f : M → ℝ) (x : M) :
    finslerDualNorm F f x = ‖finslerDiff F f x‖ := by rfl
/-- The Finsler dual norm vanishes if and only if `mvfderiv I f x = 0`. -/
theorem finslerDualNorm_eq_zero_iff (F : FinslerMetric I M) (f : M → ℝ) (x : M) :
    finslerDualNorm F f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [finslerDualNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦
    by simpa using congrArg (fun φ : StrongDual ℝ (FinslerTangent F x) ↦ φ ⟨v⟩) h,
    fun h ↦ ContinuousLinearMap.ext fun u ↦ by simp [h]⟩
/-- The Golomb–Tapia Finsler gradient `grad_M f(x) ⊆ TangentSpace I x` maximizing `Df(x)[η]` over
the dual-norm ball `F.fiberNorm x η ≤ finslerDualNorm F f x`. -/
def finslerGradient (F : FinslerMetric I M) (f : M → ℝ) (x : M) : Set (TangentSpace I x) :=
  (FinslerTangent.equivModel F x) '' NormedSpace.metricGradientSet (finslerDiff F f x)
private theorem mem_finslerGradient_iff_mem_set {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {η : TangentSpace I x} :
    η ∈ finslerGradient F f x ↔
      (⟨η⟩ : FinslerTangent F x) ∈ NormedSpace.metricGradientSet (finslerDiff F f x) := by
  simp only [finslerGradient, Set.mem_image, FinslerTangent.equivModel_apply]
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ FinslerTangent.ext hEq ▸ hu, fun h ↦ ⟨⟨η⟩, h, rfl⟩⟩
/-- Variational argmax characterization of membership in `finslerGradient F f x`. -/
@[simp, grind =] theorem mem_finslerGradient_iff {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {η : TangentSpace I x} :
    η ∈ finslerGradient F f x ↔
      F.fiberNorm x η ≤ finslerDualNorm F f x ∧
        ∀ v : TangentSpace I x, F.fiberNorm x v ≤ finslerDualNorm F f x →
          mvfderiv I f x v ≤ mvfderiv I f x η := by
  rw [mem_finslerGradient_iff_mem_set, NormedSpace.mem_metricGradientSet_iff]
  simp only [FinslerTangent.norm_eq_fiberNorm, ← finslerDualNorm_def, finslerDiff_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv ↦ h2 ⟨v⟩ hv⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv ↦ h2 v.toTangent hv⟩⟩
/-- Every element `g ∈ finslerGradient F f x` has fiber norm equal to `finslerDualNorm F f x`. -/
theorem fiberNorm_eq_of_mem_finslerGradient {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {g : TangentSpace I x} (hg : g ∈ finslerGradient F f x) :
    F.fiberNorm x g = finslerDualNorm F f x := by
  simpa only [FinslerTangent.norm_eq_fiberNorm, ← finslerDualNorm_def] using
    NormedSpace.norm_eq_of_mem_metricGradientSet (mem_finslerGradient_iff_mem_set.mp hg)
/-- Evaluating `mvfderiv I f x` on `g` and `-g` for `g ∈ finslerGradient F f x` gives the squared
dual norm and squared fiber norm (negated for `-g`). -/
theorem mvfderiv_apply_of_mem_finslerGradient {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {g : TangentSpace I x} (hg : g ∈ finslerGradient F f x) :
    mvfderiv I f x g = (finslerDualNorm F f x) ^ 2 ∧
      mvfderiv I f x g = (F.fiberNorm x g) ^ 2 ∧
      mvfderiv I f x (-g) = -(finslerDualNorm F f x) ^ 2 ∧
      mvfderiv I f x (-g) = -(F.fiberNorm x g) ^ 2 := by
  have h1 : mvfderiv I f x g = (finslerDualNorm F f x) ^ 2 := by
    simpa only [finslerDiff_apply, ← finslerDualNorm_def] using
      (NormedSpace.mem_metricGradientSet_iff_eq_norm_sq.mp
        (mem_finslerGradient_iff_mem_set.mp hg)).2
  have h2 : mvfderiv I f x g = (F.fiberNorm x g) ^ 2 := by
    rw [h1, fiberNorm_eq_of_mem_finslerGradient hg]
  rw [map_neg]; exact ⟨h1, h2, by linarith, by linarith⟩
/-- For every Finsler metric `F`, `finslerGradient F f x` is closed and convex. -/
theorem isClosed_and_convex_finslerGradient (F : FinslerMetric I M) (f : M → ℝ) (x : M) :
    IsClosed (finslerGradient F f x) ∧ Convex ℝ (finslerGradient F f x) :=
  ⟨(FinslerTangent.equivModel F x).toHomeomorph.isClosed_image.mpr
      (NormedSpace.isClosed_metricGradientSet (finslerDiff F f x)),
    (NormedSpace.convex_metricGradientSet (finslerDiff F f x)).linear_image
      (FinslerTangent.equivModel F x).toLinearMap⟩
/-- On a manifold modeled on a reflexive Banach space `E`, `finslerGradient F f x` is nonempty. -/
theorem finslerGradient_nonempty_of_reflexive (F : FinslerMetric I M)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (f : M → ℝ) (x : M) :
    (finslerGradient F f x).Nonempty := by
  obtain ⟨u, hu⟩ := NormedSpace.metricGradientSet_nonempty_of_reflexive
    ((FinslerTangent.equivModelSpace F x).surjective_inclusionInDoubleDual_iff.mpr hrefl)
    (finslerDiff F f x)
  exact ⟨u.toTangent, ⟨u, hu, FinslerTangent.equivModel_apply F x u⟩⟩
/-- When `E` is reflexive and `FinslerTangent F x` is strictly convex, `finslerGradient F f x` is
a singleton. -/
theorem existsUnique_mem_finslerGradient (F : FinslerMetric I M)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (f : M → ℝ) (x : M)
    [StrictConvexSpace ℝ (FinslerTangent F x)] :
    ∃! η : TangentSpace I x, η ∈ finslerGradient F f x := by
  obtain ⟨η, hη⟩ := finslerGradient_nonempty_of_reflexive F hrefl f x
  have hsub :=
    (NormedSpace.subsingleton_metricGradientSet_of_strictConvex (finslerDiff F f x)).image
      (FinslerTangent.equivModel F x)
  exact ⟨η, hη, fun y hy ↦ hsub hy hη⟩

section RiemannianSpecialization
open scoped Bundle

variable (I M) in
/-- Canonical `FinslerMetric` induced by a continuous Riemannian bundle on `TangentSpace I`. -/
def FinslerMetric.ofRiemannian [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : FinslerMetric I M where
  fiberNorm _ v := ‖v‖
  nonneg _ _ := norm_nonneg _
  eq_zero _ _ h := norm_eq_zero.mp h
  smul _ c v := by rw [norm_smul, Real.norm_eq_abs]
  add_le _ v w := norm_add_le v w
  cLow x := (‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x‖ + 1)⁻¹
  cHigh x := ‖(trivializationAt E (TangentSpace I) x).symmL ℝ x‖ + 1
  cLow_pos _ := inv_pos.mpr (by positivity)
  cHigh_pos _ := by positivity
  le_fiberNorm x v := by
    let T₁ := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
    have hT₁ : T₁ v = tangentSpaceCastModel I x v :=
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (I := I) x v
    have hle : ‖tangentSpaceCastModel I x v‖ ≤ (‖T₁‖ + 1) * ‖v‖ :=
      hT₁ ▸ (T₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
    rwa [inv_mul_le_iff₀ (by positivity)]
  fiberNorm_le x v := by
    let e := trivializationAt E (TangentSpace I) x
    have h2 : e.symmL ℝ x (tangentSpaceCastModel I x v) = v :=
      (congrArg (e.symmL ℝ x)
        (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x v).symm).trans
        (e.symmL_continuousLinearMapAt (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x) v)
    calc ‖v‖ = ‖e.symmL ℝ x (tangentSpaceCastModel I x v)‖ := by rw [h2]
      _ ≤ (‖e.symmL ℝ x‖ + 1) * ‖tangentSpaceCastModel I x v‖ :=
        ((e.symmL ℝ x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  continuous := TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)
/-- The fiber norm of `FinslerMetric.ofRiemannian I M` equals the Riemannian norm `‖v‖`. -/
@[simp, grind =] theorem FinslerMetric.ofRiemannian_fiberNorm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) (v : TangentSpace I x) :
    (FinslerMetric.ofRiemannian I M).fiberNorm x v = ‖v‖ := by rfl

section OfRiemannianInstances
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Inner product on `FinslerTangent (FinslerMetric.ofRiemannian I M) x`. -/
instance instInnerFinslerTangentOfRiemannian (x : M) :
    Inner ℝ (FinslerTangent (FinslerMetric.ofRiemannian I M) x) :=
  ⟨fun u v ↦ inner ℝ u.toTangent v.toTangent⟩
/-- Inner-product-space structure on `FinslerTangent (FinslerMetric.ofRiemannian I M) x`. -/
instance instInnerProductSpaceFinslerTangentOfRiemannian (x : M) :
    InnerProductSpace ℝ (FinslerTangent (FinslerMetric.ofRiemannian I M) x) where
  norm_sq_eq_re_inner u := by
    rw [FinslerTangent.norm_eq_fiberNorm, FinslerMetric.ofRiemannian_fiberNorm]
    change ‖u.toTangent‖ ^ 2 = RCLike.re (inner ℝ u.toTangent u.toTangent)
    rw [real_inner_self_eq_norm_sq, RCLike.re_to_real]
  conj_inner_symm u v := by
    change starRingEnd ℝ (inner ℝ v.toTangent u.toTangent) = inner ℝ u.toTangent v.toTangent
    rw [starRingEnd_apply, star_trivial, real_inner_comm]
  add_left u v w := inner_add_left u.toTangent v.toTangent w.toTangent
  smul_left u v r := inner_smul_left u.toTangent v.toTangent r
/-- On a Hilbert-modeled Riemannian manifold, `finslerGradient` is the Riesz-dual singleton. -/
theorem finslerGradient_ofRiemannian_eq_singleton [CompleteSpace E] (f : M → ℝ) (x : M) :
    finslerGradient (FinslerMetric.ofRiemannian I M) f x =
      {((InnerProductSpace.toDual ℝ
        (FinslerTangent (FinslerMetric.ofRiemannian I M) x)).symm
        (finslerDiff (FinslerMetric.ofRiemannian I M) f x)).toTangent} := by
  change (FinslerTangent.equivModel _ x) '' NormedSpace.metricGradientSet _ = _
  rw [InnerProductSpace.metricGradientSet_eq_singleton]; simp
/-- On a finite-dimensional Riemannian manifold, `finslerGradient` equals `{mgradient I f x}`. -/
theorem finslerGradient_ofRiemannian_eq_singleton_mgradient [FiniteDimensional ℝ E]
    (f : M → ℝ) (x : M) :
    finslerGradient (FinslerMetric.ofRiemannian I M) f x =
      {TauCeti.Manifold.mgradient I f x} := by
  rw [finslerGradient_ofRiemannian_eq_singleton]; congr 1
  rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
  exact (InnerProductSpace.toDual_symm_apply :
    inner ℝ ((InnerProductSpace.toDual ℝ
      (FinslerTangent (FinslerMetric.ofRiemannian I M) x)).symm
      (finslerDiff (FinslerMetric.ofRiemannian I M) f x))
      (⟨v⟩ : FinslerTangent (FinslerMetric.ofRiemannian I M) x) =
    finslerDiff (FinslerMetric.ofRiemannian I M) f x ⟨v⟩)

end OfRiemannianInstances
end RiemannianSpecialization
end FinslerGradient

/-! ### 4. Finsler Manifold Optimization Compatibility & Witnesses (Section 5.2.2) -/

section FinslerOptimization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Metric-free sufficient descent condition `Df(x)[d] ≤ -c * Df(x)[g]`. -/
def IsFinslerSuffDescent (f : M → ℝ) (x : M) (g : TangentSpace I x) (c : ℝ)
    (d : TangentSpace I x) : Prop := mvfderiv I f x d ≤ -c * mvfderiv I f x g
/-- Unfolding characterization of `IsFinslerSuffDescent`. -/
@[simp, grind =] theorem isFinslerSuffDescent_iff (f : M → ℝ) (x : M) (g : TangentSpace I x)
    (c : ℝ) (d : TangentSpace I x) :
    IsFinslerSuffDescent I f x g c d ↔ mvfderiv I f x d ≤ -c * mvfderiv I f x g := by rfl

section FinslerAngles
variable [IsManifold I 1 M]

/-- Finsler angle cosine `(-Df(x)[d]) / (√(Df(x)[g]) * F.fiberNorm x d)` between `-g` and `d`. -/
def finslerAngleCosine (F : FinslerMetric I M) (f : M → ℝ) (x : M) (g d : TangentSpace I x) : ℝ :=
  (-mvfderiv I f x d) / (Real.sqrt (mvfderiv I f x g) * F.fiberNorm x d)
/-- Evaluation formula for `finslerAngleCosine`. -/
@[simp, grind =] theorem finslerAngleCosine_apply (F : FinslerMetric I M) (f : M → ℝ) (x : M)
    (g d : TangentSpace I x) : finslerAngleCosine F f x g d =
      (-mvfderiv I f x d) / (Real.sqrt (mvfderiv I f x g) * F.fiberNorm x d) := by rfl
/-- Finsler angle condition `c * (√(Df(x)[g]) * F.fiberNorm x d) ≤ -Df(x)[d]`. -/
def IsFinslerAngleDir (F : FinslerMetric I M) (f : M → ℝ) (x : M) (g : TangentSpace I x)
    (c : ℝ) (d : TangentSpace I x) : Prop :=
  c * (Real.sqrt (mvfderiv I f x g) * F.fiberNorm x d) ≤ -mvfderiv I f x d
/-- Unfolding characterization of `IsFinslerAngleDir`. -/
@[simp, grind =] theorem isFinslerAngleDir_iff (F : FinslerMetric I M) (f : M → ℝ) (x : M)
    (g : TangentSpace I x) (c : ℝ) (d : TangentSpace I x) : IsFinslerAngleDir F f x g c d ↔
      c * (Real.sqrt (mvfderiv I f x g) * F.fiberNorm x d) ≤ -mvfderiv I f x d := by rfl
/-- Every nonzero vector satisfying `IsFinslerAngleDir` (`c > 0`) at a noncritical point is a
descent direction. -/
theorem isDescentDir_of_isFinslerAngleDir {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {g d : TangentSpace I x} (hg : g ∈ finslerGradient F f x) (hf : mvfderiv I f x ≠ 0)
    (hd : d ≠ 0) {c : ℝ} (hc : 0 < c) (hang : IsFinslerAngleDir F f x g c d) :
    IsDescentDir I f x d := by
  have hdual_pos : 0 < finslerDualNorm F f x := lt_of_le_of_ne (norm_nonneg _)
    fun h ↦ hf ((finslerDualNorm_eq_zero_iff F f x).mp h.symm)
  have hg_pos : 0 < mvfderiv I f x g :=
    (mvfderiv_apply_of_mem_finslerGradient hg).1 ▸ sq_pos_of_pos hdual_pos
  have hd_pos : 0 < F.fiberNorm x d :=
    lt_of_le_of_ne (F.nonneg x d) fun h ↦ hd (F.eq_zero x d h.symm)
  have hprod := mul_pos hc (mul_pos (Real.sqrt_pos.mpr hg_pos) hd_pos)
  rw [isFinslerAngleDir_iff] at hang; rw [isDescentDir_iff]; linarith
/-- Steepest-descent verification: for `g ∈ finslerGradient F f x` at a noncritical point, `-g`
satisfies descent, unit sufficient descent, unit angle condition, and unit angle cosine. -/
theorem neg_mem_finslerGradient_search_conditions {F : FinslerMetric I M} {f : M → ℝ} {x : M}
    {g : TangentSpace I x} (hg : g ∈ finslerGradient F f x) (hf : mvfderiv I f x ≠ 0) :
    IsDescentDir I f x (-g) ∧ IsFinslerSuffDescent I f x g 1 (-g) ∧
      IsFinslerAngleDir F f x g 1 (-g) ∧ finslerAngleCosine F f x g (-g) = 1 := by
  have hdual_pos : 0 < finslerDualNorm F f x := lt_of_le_of_ne (norm_nonneg _)
    fun h ↦ hf ((finslerDualNorm_eq_zero_iff F f x).mp h.symm)
  have hfn_pos : 0 < F.fiberNorm x g := (fiberNorm_eq_of_mem_finslerGradient hg).symm ▸ hdual_pos
  obtain ⟨_, hg_pos, _, hneg⟩ := mvfderiv_apply_of_mem_finslerGradient hg
  have hfn_neg : F.fiberNorm x (-g) = F.fiberNorm x g := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using F.smul x (-1) g
  have hsqrt : Real.sqrt (mvfderiv I f x g) = F.fiberNorm x g := by
    rw [hg_pos, Real.sqrt_sq hfn_pos.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isDescentDir_iff, hneg]; linarith [sq_pos_of_pos hfn_pos]
  · rw [isFinslerSuffDescent_iff, hneg, hg_pos]; linarith
  · rw [isFinslerAngleDir_iff, hneg, hsqrt, hfn_neg]; linarith [sq (F.fiberNorm x g)]
  · rw [finslerAngleCosine_apply, hneg, hsqrt, hfn_neg, neg_neg, sq]
    exact div_self (mul_pos hfn_pos hfn_pos).ne'

end FinslerAngles

/-- Nonnegative hybrid conjugate-gradient combination `max (min β₁ β₂) 0`. -/
def finslerBetaHybrid (β₁ β₂ : ℝ) : ℝ := max (min β₁ β₂) 0
/-- Evaluation formula for `finslerBetaHybrid`. -/
@[simp, grind =] theorem finslerBetaHybrid_apply (β₁ β₂ : ℝ) :
    finslerBetaHybrid β₁ β₂ = max (min β₁ β₂) 0 := by rfl

section MetricFreeStepFormulas
variable (I)

/-- Metric-free Polyak step size `(f x - fStar) / Df(x)[g]` on a Finsler manifold. -/
def finslerPolyakStep (f : M → ℝ) (x : M) (g : TangentSpace I x) (fStar : ℝ) : ℝ :=
  (f x - fStar) / mvfderiv I f x g
/-- Evaluation formula for `finslerPolyakStep`. -/
@[simp, grind =] theorem finslerPolyakStep_apply (f : M → ℝ) (x : M) (g : TangentSpace I x)
    (fStar : ℝ) : finslerPolyakStep I f x g fStar = (f x - fStar) / mvfderiv I f x g := by rfl
/-- Metric-free long Barzilai–Borwein step size on a Finsler manifold. -/
def finslerBBLong (f : M → ℝ) (xPrev xCurr : M) (αPrev : ℝ) (gPrev : TangentSpace I xPrev)
    (tgPrev : TangentSpace I xCurr) : ℝ :=
  (αPrev * mvfderiv I f xPrev gPrev) / (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tgPrev)
/-- Evaluation formula for `finslerBBLong`. -/
@[simp, grind =] theorem finslerBBLong_apply (f : M → ℝ) (xPrev xCurr : M) (αPrev : ℝ)
    (gPrev : TangentSpace I xPrev) (tgPrev : TangentSpace I xCurr) :
    finslerBBLong I f xPrev xCurr αPrev gPrev tgPrev = (αPrev * mvfderiv I f xPrev gPrev) /
      (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tgPrev) := by rfl
/-- Metric-free short Barzilai–Borwein step size on a Finsler manifold. -/
def finslerBBShort (f : M → ℝ) (xPrev xCurr : M) (αPrev : ℝ) (gPrev : TangentSpace I xPrev)
    (gCurr tgPrev : TangentSpace I xCurr) : ℝ :=
  (αPrev * (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tgPrev)) /
    (mvfderiv I f xPrev gPrev + mvfderiv I f xCurr (gCurr - (2 : ℝ) • tgPrev))
/-- Evaluation formula for `finslerBBShort`. -/
@[simp, grind =] theorem finslerBBShort_apply (f : M → ℝ) (xPrev xCurr : M) (αPrev : ℝ)
    (gPrev : TangentSpace I xPrev) (gCurr tgPrev : TangentSpace I xCurr) :
    finslerBBShort I f xPrev xCurr αPrev gPrev gCurr tgPrev =
      (αPrev * (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tgPrev)) /
        (mvfderiv I f xPrev gPrev + mvfderiv I f xCurr (gCurr - (2 : ℝ) • tgPrev)) := by rfl
/-- Metric-free Hestenes–Stiefel conjugate-gradient parameter on a Finsler manifold. -/
def finslerBetaHS (f : M → ℝ) (xPrev xCurr : M) (dPrev : TangentSpace I xPrev)
    (gCurr tgPrev tdPrev : TangentSpace I xCurr) : ℝ :=
  mvfderiv I f xCurr (gCurr - tgPrev) / (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev)
/-- Evaluation formula for `finslerBetaHS`. -/
@[simp, grind =] theorem finslerBetaHS_apply (f : M → ℝ) (xPrev xCurr : M)
    (dPrev : TangentSpace I xPrev) (gCurr tgPrev tdPrev : TangentSpace I xCurr) :
    finslerBetaHS I f xPrev xCurr dPrev gCurr tgPrev tdPrev =
      mvfderiv I f xCurr (gCurr - tgPrev) /
        (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev) := by rfl
/-- Standard metric-free Fletcher–Reeves ratio `Df(xCurr)[gCurr] / Df(xPrev)[gPrev]`. -/
def finslerBetaFR (f : M → ℝ) (xPrev xCurr : M) (gPrev : TangentSpace I xPrev)
    (gCurr : TangentSpace I xCurr) : ℝ := mvfderiv I f xCurr gCurr / mvfderiv I f xPrev gPrev
/-- Evaluation formula for `finslerBetaFR`. -/
@[simp, grind =] theorem finslerBetaFR_apply (f : M → ℝ) (xPrev xCurr : M)
    (gPrev : TangentSpace I xPrev) (gCurr : TangentSpace I xCurr) :
    finslerBetaFR I f xPrev xCurr gPrev gCurr =
      mvfderiv I f xCurr gCurr / mvfderiv I f xPrev gPrev := by rfl
/-- Inverted Fletcher–Reeves ratio `Df(xPrev)[gPrev] / Df(xCurr)[gCurr]` (matching the inverted
ratio in Section 3, Algorithms 1–2). -/
def finslerPrintedBetaFR (f : M → ℝ) (xPrev xCurr : M) (gPrev : TangentSpace I xPrev)
    (gCurr : TangentSpace I xCurr) : ℝ := mvfderiv I f xPrev gPrev / mvfderiv I f xCurr gCurr
/-- Evaluation formula for `finslerPrintedBetaFR`. -/
@[simp, grind =] theorem finslerPrintedBetaFR_apply (f : M → ℝ) (xPrev xCurr : M)
    (gPrev : TangentSpace I xPrev) (gCurr : TangentSpace I xCurr) :
    finslerPrintedBetaFR I f xPrev xCurr gPrev gCurr =
      mvfderiv I f xPrev gPrev / mvfderiv I f xCurr gCurr := by rfl
/-- Metric-free Polak–Ribière–Polyak conjugate-gradient parameter on a Finsler manifold. -/
def finslerBetaPRP (f : M → ℝ) (xPrev xCurr : M) (gPrev : TangentSpace I xPrev)
    (gCurr tgPrev : TangentSpace I xCurr) : ℝ :=
  mvfderiv I f xCurr (gCurr - tgPrev) / mvfderiv I f xPrev gPrev
/-- Evaluation formula for `finslerBetaPRP`. -/
@[simp, grind =] theorem finslerBetaPRP_apply (f : M → ℝ) (xPrev xCurr : M)
    (gPrev : TangentSpace I xPrev) (gCurr tgPrev : TangentSpace I xCurr) :
    finslerBetaPRP I f xPrev xCurr gPrev gCurr tgPrev =
      mvfderiv I f xCurr (gCurr - tgPrev) / mvfderiv I f xPrev gPrev := by rfl
/-- Standard metric-free Dai–Yuan parameter with `Df(xCurr)[gCurr]` in the numerator. -/
def finslerBetaDY (f : M → ℝ) (xPrev xCurr : M) (dPrev : TangentSpace I xPrev)
    (gCurr tdPrev : TangentSpace I xCurr) : ℝ :=
  mvfderiv I f xCurr gCurr / (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev)
/-- Evaluation formula for `finslerBetaDY`. -/
@[simp, grind =] theorem finslerBetaDY_apply (f : M → ℝ) (xPrev xCurr : M)
    (dPrev : TangentSpace I xPrev) (gCurr tdPrev : TangentSpace I xCurr) :
    finslerBetaDY I f xPrev xCurr dPrev gCurr tdPrev =
      mvfderiv I f xCurr gCurr / (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev) := by rfl
/-- Auxiliary previous-gradient numerator Dai–Yuan ratio with `Df(xPrev)[gPrev]` in the
numerator. -/
def finslerPrintedBetaDY (f : M → ℝ) (xPrev xCurr : M) (gPrev dPrev : TangentSpace I xPrev)
    (tdPrev : TangentSpace I xCurr) : ℝ :=
  mvfderiv I f xPrev gPrev / (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev)
/-- Evaluation formula for `finslerPrintedBetaDY`. -/
@[simp, grind =] theorem finslerPrintedBetaDY_apply (f : M → ℝ) (xPrev xCurr : M)
    (gPrev dPrev : TangentSpace I xPrev) (tdPrev : TangentSpace I xCurr) :
    finslerPrintedBetaDY I f xPrev xCurr gPrev dPrev tdPrev =
      mvfderiv I f xPrev gPrev / (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev) := by rfl

end MetricFreeStepFormulas

/-- On an arbitrary (possibly infinite-dimensional) Finsler manifold `(M, F)`, evaluating
sufficient descent, angle cosine, Polyak step size, and Fletcher–Reeves and Dai–Yuan parameters at
Finsler gradients replaces every self-pairing by the squared Finsler fiber norm. -/
theorem finslerStepsAndRCG_of_mem_finslerGradient [IsManifold I 1 M] {F : FinslerMetric I M}
    {f : M → ℝ} {xPrev xCurr : M} {gPrev : TangentSpace I xPrev} {gCurr : TangentSpace I xCurr}
    (hgPrev : gPrev ∈ finslerGradient F f xPrev) (hgCurr : gCurr ∈ finslerGradient F f xCurr)
    (c fStar : ℝ) (d dPrev : TangentSpace I xPrev) (tdPrev : TangentSpace I xCurr) :
    (IsFinslerSuffDescent I f xPrev gPrev c d ↔
        mvfderiv I f xPrev d ≤ -c * (F.fiberNorm xPrev gPrev) ^ 2) ∧
      finslerAngleCosine F f xPrev gPrev d =
        (-mvfderiv I f xPrev d) / (F.fiberNorm xPrev gPrev * F.fiberNorm xPrev d) ∧
      finslerPolyakStep I f xPrev gPrev fStar =
        (f xPrev - fStar) / (F.fiberNorm xPrev gPrev) ^ 2 ∧
      finslerBetaFR I f xPrev xCurr gPrev gCurr =
        (F.fiberNorm xCurr gCurr) ^ 2 / (F.fiberNorm xPrev gPrev) ^ 2 ∧
      finslerBetaDY I f xPrev xCurr dPrev gCurr tdPrev = (F.fiberNorm xCurr gCurr) ^ 2 /
        (mvfderiv I f xCurr tdPrev - mvfderiv I f xPrev dPrev) := by
  have hp := (mvfderiv_apply_of_mem_finslerGradient hgPrev).2.1
  have hc := (mvfderiv_apply_of_mem_finslerGradient hgCurr).2.1
  simp only [isFinslerSuffDescent_iff, finslerAngleCosine_apply, finslerPolyakStep_apply,
    finslerBetaFR_apply, finslerBetaDY_apply, hp, hc, Real.sqrt_sq (F.nonneg xPrev gPrev), and_self]

section RiemannianCompatSpecialization
open scoped Bundle
variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On a finite-dimensional Riemannian manifold, the metric-free Finsler search-direction, Polyak,
and conjugate-gradient formulas specialize to the Riemannian inner-product expressions. -/
theorem finslerStepsAndRCG_ofRiemannian
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (xPrev xCurr : M) (c fStar : ℝ) (d dPrev : TangentSpace I xPrev)
    (tgPrev tdPrev : TangentSpace I xCurr) :
    let gPrev := TauCeti.Manifold.mgradient I f xPrev
    let gCurr := TauCeti.Manifold.mgradient I f xCurr
    (IsFinslerSuffDescent I f xPrev gPrev c d ↔ inner ℝ gPrev d ≤ -c * ‖gPrev‖ ^ 2) ∧
      finslerAngleCosine (FinslerMetric.ofRiemannian I M) f xPrev gPrev d =
        (-inner ℝ gPrev d) / (‖gPrev‖ * ‖d‖) ∧
      finslerPolyakStep I f xPrev gPrev fStar = (f xPrev - fStar) / ‖gPrev‖ ^ 2 ∧
      finslerBetaHS I f xPrev xCurr dPrev gCurr tgPrev tdPrev =
        inner ℝ gCurr (gCurr - tgPrev) / (inner ℝ gCurr tdPrev - inner ℝ gPrev dPrev) ∧
      finslerBetaFR I f xPrev xCurr gPrev gCurr = ‖gCurr‖ ^ 2 / ‖gPrev‖ ^ 2 ∧
      finslerPrintedBetaFR I f xPrev xCurr gPrev gCurr = ‖gPrev‖ ^ 2 / ‖gCurr‖ ^ 2 ∧
      finslerBetaPRP I f xPrev xCurr gPrev gCurr tgPrev =
        inner ℝ gCurr (gCurr - tgPrev) / ‖gPrev‖ ^ 2 ∧
      finslerBetaDY I f xPrev xCurr dPrev gCurr tdPrev =
        ‖gCurr‖ ^ 2 / (inner ℝ gCurr tdPrev - inner ℝ gPrev dPrev) ∧
      finslerPrintedBetaDY I f xPrev xCurr gPrev dPrev tdPrev =
        ‖gPrev‖ ^ 2 / (inner ℝ gCurr tdPrev - inner ℝ gPrev dPrev) := by
  dsimp only [IsFinslerSuffDescent, finslerAngleCosine, finslerPolyakStep, finslerBetaHS,
    finslerBetaFR, finslerPrintedBetaFR, finslerBetaPRP, finslerBetaDY, finslerPrintedBetaDY]
  simp only [FinslerMetric.ofRiemannian_fiberNorm, TauCeti.Manifold.inner_mgradient,
    TauCeti.Manifold.mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), and_self]
/-- Under an isometric vector transport on a finite-dimensional Riemannian manifold, the
metric-free long and short Barzilai–Borwein formulas recover the Riemannian step sizes. -/
theorem finslerBB_ofRiemannian {R : Retraction I M} {T : VectorTransport R}
    (hiso : IsIsometricVectorTransport T) (f : M → ℝ) (xPrev : M)
    (v : TangentSpace I xPrev) (αPrev : ℝ) :
    let xCurr := R xPrev v
    let gPrev := TauCeti.Manifold.mgradient I f xPrev
    let gCurr := TauCeti.Manifold.mgradient I f xCurr
    let tgPrev := T xPrev v gPrev
    finslerBBLong I f xPrev xCurr αPrev gPrev tgPrev =
        (αPrev * ‖gPrev‖ ^ 2) / inner ℝ tgPrev (tgPrev - gCurr) ∧
      finslerBBShort I f xPrev xCurr αPrev gPrev gCurr tgPrev =
        (αPrev * inner ℝ tgPrev (tgPrev - gCurr)) / ‖gCurr - tgPrev‖ ^ 2 := by
  intro xCurr gPrev gCurr tgPrev; dsimp only [finslerBBLong, finslerBBShort]
  have hp : mvfderiv I f xPrev gPrev = ‖gPrev‖ ^ 2 := by
    rw [TauCeti.Manifold.mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
  have hp_in : mvfderiv I f xPrev gPrev = inner ℝ tgPrev tgPrev := by
    rw [TauCeti.Manifold.mvfderiv_apply_mgradient, hiso.inner_eq xPrev v gPrev gPrev]
  have hc1 := (TauCeti.Manifold.inner_mgradient_right (f := f) (x := xCurr) tgPrev).symm
  have hc2 : mvfderiv I f xCurr (gCurr - (2 : ℝ) • tgPrev) =
      inner ℝ gCurr gCurr - 2 * inner ℝ gCurr tgPrev := by
    rw [← TauCeti.Manifold.inner_mgradient, inner_sub_right, inner_smul_right]
  refine ⟨by nth_rw 1 [hp]; rw [hp_in, hc1, ← inner_sub_right], ?_⟩
  rw [hp_in, hc1, hc2, ← inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; congr 1; ring

end RiemannianCompatSpecialization
end FinslerOptimization

section ConcreteFinslerWitnesses

/-- Constant `FinslerMetric` induced by the ambient norm on any real normed space `E`. -/
def FinslerMetric.ofNormedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FinslerMetric 𝓘(ℝ, E) E where
  fiberNorm x v := ‖NormedSpace.fromTangentSpace x v‖
  nonneg _ _ := norm_nonneg _
  eq_zero x _ h := (NormedSpace.fromTangentSpace x).injective (norm_eq_zero.mp h)
  smul x c v := by rw [map_smul, norm_smul, Real.norm_eq_abs]
  add_le x v w := by rw [map_add]; exact norm_add_le _ _
  cLow _ := 1
  cHigh _ := 1
  cLow_pos _ := zero_lt_one
  cHigh_pos _ := zero_lt_one
  le_fiberNorm _ _ := by rw [one_mul]; exact le_rfl
  fiberNorm_le _ _ := by rw [one_mul]; exact le_rfl
  continuous := continuous_snd.norm.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
/-- Fiber norm evaluation for `FinslerMetric.ofNormedSpace`. -/
@[simp, grind =] theorem FinslerMetric.ofNormedSpace_fiberNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    (FinslerMetric.ofNormedSpace E).fiberNorm x v = ‖NormedSpace.fromTangentSpace x v‖ := by rfl
/-- Linear isometry equivalence between `FinslerTangent (FinslerMetric.ofNormedSpace E) x` and
`E`. -/
def FinslerTangent.equivNormedSpaceIsometry (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : FinslerTangent (FinslerMetric.ofNormedSpace E) x ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (FinslerTangent.equivModelSpace (FinslerMetric.ofNormedSpace E) x).toLinearEquiv
  norm_map' u := by
    change ‖FinslerTangent.equivModelSpace (FinslerMetric.ofNormedSpace E) x u‖ = ‖u‖
    rw [FinslerTangent.equivModelSpace_apply, FinslerTangent.norm_eq_fiberNorm,
      FinslerMetric.ofNormedSpace_fiberNorm]; rfl
/-- On any normed space `E`, `finslerGradient (FinslerMetric.ofNormedSpace E) f x` agrees with the
tangent-space image of `NormedSpace.metricGradient f x`. -/
theorem finslerGradient_ofNormedSpace_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    finslerGradient (FinslerMetric.ofNormedSpace E) f x =
      (NormedSpace.fromTangentSpace x).symm '' NormedSpace.metricGradient f x := by
  let φ := FinslerTangent.equivNormedSpaceIsometry E x
  let ψ : FinslerTangent (FinslerMetric.ofNormedSpace E) x →L[ℝ] E :=
    φ.toLinearIsometry.toContinuousLinearMap
  have hdiff : finslerDiff (FinslerMetric.ofNormedSpace E) f x = (fderiv ℝ f x).comp ψ :=
    ContinuousLinearMap.ext fun u ↦ by
      change mvfderiv 𝓘(ℝ, E) f x u.toTangent = fderiv ℝ f x (φ u)
      rw [TauCeti.mvfderiv_eq_fderiv_apply]; rfl
  have hdn : finslerDualNorm (FinslerMetric.ofNormedSpace E) f x = ‖fderiv ℝ f x‖ := by
    rw [finslerDualNorm_def, hdiff]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    · simpa [ψ, φ.norm_map] using (fderiv ℝ f x).le_opNorm (φ u)
    · simpa [ψ, φ.apply_symm_apply, φ.symm.norm_map] using
        ((fderiv ℝ f x).comp ψ).le_opNorm (φ.symm v)
  ext η; rw [mem_finslerGradient_iff, Set.mem_image]
  refine ⟨fun ⟨hn, hmax⟩ ↦ ⟨NormedSpace.fromTangentSpace x η,
    NormedSpace.mem_metricGradient_iff.mpr ⟨by rwa [FinslerMetric.ofNormedSpace_fiberNorm, hdn]
      at hn, fun v hv ↦ ?_⟩, by simp⟩, fun ⟨w, hw, hEq⟩ ↦ ?_⟩
  · have hle := hmax ((NormedSpace.fromTangentSpace x).symm v)
      (by simpa [FinslerMetric.ofNormedSpace_fiberNorm, hdn] using hv)
    rwa [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply] at hle
  · subst hEq; rw [NormedSpace.mem_metricGradient_iff] at hw
    refine ⟨by simpa [FinslerMetric.ofNormedSpace_fiberNorm, hdn] using hw.1, fun v hv ↦ ?_⟩
    have hle := hw.2 (NormedSpace.fromTangentSpace x v)
      (by rwa [FinslerMetric.ofNormedSpace_fiberNorm, hdn] at hv)
    rwa [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply]

local instance instFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Non-Riemannian strictly convex Finsler witness on `PiLp 4 (fun _ : Fin 2 ↦ ℝ)`: the `ℓ⁴` norm
violates the parallelogram law, yet every function admits a unique Finsler gradient everywhere. -/
theorem ellFour_nonRiemannian_and_unique_finslerGradient :
    (let u : PiLp 4 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 4 ![1, 1]
     let v : PiLp 4 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 4 ![1, -1]
     ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ∧
      ∀ (f : PiLp 4 (fun _ : Fin 2 ↦ ℝ) → ℝ) (x : PiLp 4 (fun _ : Fin 2 ↦ ℝ)),
        ∃! η, η ∈ finslerGradient
          (FinslerMetric.ofNormedSpace (PiLp 4 (fun _ : Fin 2 ↦ ℝ))) f x := by
  refine ⟨?_, fun f x ↦ ?_⟩
  · intro u v heq
    have hnorm (w : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) (c : ℝ) (hc : 0 ≤ c)
        (hw : ‖w 0‖ ^ (4 : ℝ) + ‖w 1‖ ^ (4 : ℝ) = c ^ (4 : ℝ)) : ‖w‖ = c := by
      rw [PiLp.norm_eq_sum (by norm_num), Fin.sum_univ_two]; norm_num at hw ⊢
      rw [hw, ← Real.rpow_natCast c 4, ← Real.rpow_mul hc]; norm_num
    have hu : ‖u‖ ^ 2 = Real.sqrt 2 := by
      rw [hnorm u ((2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity)
        (by change ‖(1 : ℝ)‖ ^ (4 : ℝ) + ‖(1 : ℝ)‖ ^ (4 : ℝ) = _
            rw [← Real.rpow_mul (by norm_num)]; norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have hv : ‖v‖ ^ 2 = Real.sqrt 2 := by
      rw [hnorm v ((2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity)
        (by change ‖(1 : ℝ)‖ ^ (4 : ℝ) + ‖(-1 : ℝ)‖ ^ (4 : ℝ) = _
            rw [← Real.rpow_mul (by norm_num)]; norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have huv_add : ‖u + v‖ = 2 := hnorm (u + v) 2 (by norm_num)
      (by change ‖(1 : ℝ) + 1‖ ^ (4 : ℝ) + ‖(1 : ℝ) + (-1)‖ ^ (4 : ℝ) = _; norm_num)
    have huv_sub : ‖u - v‖ = 2 := hnorm (u - v) 2 (by norm_num)
      (by change ‖(1 : ℝ) - 1‖ ^ (4 : ℝ) + ‖(1 : ℝ) - (-1)‖ ^ (4 : ℝ) = _; norm_num)
    rw [hu, hv, huv_add, huv_sub] at heq
    have hsqrt_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · let _ : StrictConvexSpace ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :=
      PiLp.strictConvexSpace (by norm_num) (by norm_num)
    let _ : StrictConvexSpace ℝ
        (FinslerTangent (FinslerMetric.ofNormedSpace (PiLp 4 (fun _ : Fin 2 ↦ ℝ))) x) :=
      (FinslerTangent.equivNormedSpaceIsometry _ x).strictConvexSpace_iff.mpr inferInstance
    exact existsUnique_mem_finslerGradient _
      (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
        (𝕜 := ℝ) (E := PiLp 4 (fun _ : Fin 2 ↦ ℝ))) f x
/-- Non-strictly convex Finsler witness on `Fin 2 → ℝ` (`ℓ^∞` norm): the coordinate projection
admits multiple distinct Finsler gradients at `0`, so `finslerGradient` is not a subsingleton. -/
theorem ellInfty_finslerGradient_not_subsingleton :
    let F := FinslerMetric.ofNormedSpace (Fin 2 → ℝ)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    (NormedSpace.fromTangentSpace (0 : Fin 2 → ℝ)).symm ![1, 1] ∈ finslerGradient F f 0 ∧
      (NormedSpace.fromTangentSpace (0 : Fin 2 → ℝ)).symm ![1, -1] ∈ finslerGradient F f 0 ∧
      ¬ (finslerGradient F f 0).Subsingleton := by
  intro F f
  let ℓ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) 0
  have hf_ell : f = ⇑ℓ := rfl
  have hnorm : ‖ℓ‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound ℓ zero_le_one fun x ↦ by
      simpa [ℓ, one_mul] using norm_le_pi_norm x 0)
    (by have h1 := ℓ.le_opNorm ![1, 1]; have hval : ‖ℓ ![1, 1]‖ = 1 := by simp [ℓ]
        have hv : ‖(![1, 1] : Fin 2 → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
        rw [hval] at h1; nlinarith [norm_nonneg ℓ])
  have hv (s : ℝ) (hs : |s| ≤ 1) : ![1, s] ∈ NormedSpace.metricGradientSet ℓ := by
    rw [NormedSpace.mem_metricGradientSet_iff_eq_norm_sq, hnorm]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [hs],
      by simp [ℓ]⟩
  obtain ⟨_, _, _, _, _, hnot⟩ := NormedSpace.not_subsingleton_metricGradientSet_pi_fin_two
  have hf_eq := NormedSpace.metricGradient_of_hasFDerivAt (x := (0 : Fin 2 → ℝ)) ℓ.hasFDerivAt
  have hmem (s : ℝ) (hs : |s| ≤ 1) :
      (NormedSpace.fromTangentSpace (0 : Fin 2 → ℝ)).symm ![1, s] ∈ finslerGradient F f 0 := by
    rw [finslerGradient_ofNormedSpace_eq, hf_ell, hf_eq]; exact ⟨![1, s], hv s hs, rfl⟩
  refine ⟨hmem 1 (by norm_num), hmem (-1) (by norm_num), fun hsub ↦ ?_⟩
  rw [finslerGradient_ofNormedSpace_eq] at hsub
  exact hnot fun x hx y hy ↦
    (NormedSpace.fromTangentSpace (0 : Fin 2 → ℝ)).symm.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
/-- Non-reflexive Banach–Finsler witness on `lp (fun _ : ℕ ↦ ℝ) 1`: there exists a continuous
linear functional whose Finsler gradient at `0` is empty. -/
theorem ellOne_finslerGradient_empty :
    let E := lp (fun _ : ℕ ↦ ℝ) 1
    let F := FinslerMetric.ofNormedSpace E
    ∃ ℓ : StrongDual ℝ E, finslerGradient F (fun x : E ↦ ℓ x) 0 = ∅ := by
  intro E F
  obtain ⟨ℓ, _, _, hemp⟩ := NormedSpace.metricGradientSet_lp_one_eq_empty
  exact ⟨ℓ, by rw [finslerGradient_ofNormedSpace_eq, hemp, Set.image_empty]⟩

end ConcreteFinslerWitnesses
end Papers.arxiv_2606_09465
end
