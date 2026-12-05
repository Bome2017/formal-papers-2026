module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kanno, Rei Nishimura, Hiroshi
   Yamauchi, Yoshi-aki Shimada, "Gauge Geometry of Hodge Zero-Mode Transport in
   Parameter-Dependent Topological Data Analysis", arXiv:2605.28326v1,
   https://arxiv.org/abs/2605.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2605_28326.ZeroModeBundle
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Kato Parallel Transport, Path-Ordered Exponential, and Holonomy

Formalizes Kato parallel transport along `C¹` and piecewise `C¹` curves, intrinsic holonomy
`U_γ : E₀(x) ≃ₗᵢ[ℂ] E₀(x)`, the path-ordered exponential `U_γ = P exp(-∫_γ A)` in local
orthonormal frames, frame-intrinsic equivalence, unitarity, gauge conjugation
`U'_γ = g(γ(0))⁻¹ U_γ g(γ(0))`, and gauge invariance of trace, determinant, and spectrum from
arXiv:2605.28326v1 (§3.4 and Appendix A).

All proofs rely only on standard Lean axioms.
-/

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2605_28326

public section

/-! ## Private Operator-Calculus & Unitary-Conjugation Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def adjointCLM {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] :
    (F →L[ℂ] G) →L[ℝ] (G →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.adjoint
      map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
      map_smul' := fun c T ↦ by
        rw [show (c : ℝ) • T = (c : ℂ) • T from (Complex.coe_smul c T).symm, map_smulₛₗ]
        simp }
    1 (fun T ↦ by
      change ‖T.adjoint‖ ≤ 1 * ‖T‖
      rw [one_mul, ContinuousLinearMap.adjoint.norm_map])

private noncomputable def compBilinCLM {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K] :
    (G →L[ℂ] K) →L[ℝ] (F →L[ℂ] G) →L[ℝ] (F →L[ℂ] K) :=
  LinearMap.mkContinuous₂
    { toFun := fun S ↦
        { toFun := fun T ↦ S ∘L T
          map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.comp_add S T₁ T₂
          map_smul' := fun c T ↦ by ext ξ; simp }
      map_add' := fun S₁ S₂ ↦ by ext T ξ; simp
      map_smul' := fun c S ↦ by ext T ξ; simp }
    1 (fun S T ↦ by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le S T)

private lemma adjoint_one_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] :
    (1 : F →L[ℂ] F).adjoint = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]

private lemma contDiffAt_adjoint_clm {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {r : WithTop ℕ∞} {f : E → F →L[ℂ] G} {x : E} (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y ↦ (f y).adjoint) x :=
  (adjointCLM (F := F) (G := G)).contDiff.contDiffAt.comp x hf

private lemma contDiffOn_comp_clm {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {r : WithTop ℕ∞} {U : Set E} {f : E → G →L[ℂ] K} {g : E → F →L[ℂ] G}
    (hf : ContDiffOn ℝ r f U) (hg : ContDiffOn ℝ r g U) :
    ContDiffOn ℝ r (fun y ↦ f y ∘L g y) U :=
  ((compBilinCLM (F := F) (G := G) (K := K)).isBoundedBilinearMap.contDiff).comp_contDiffOn
    (hf.prodMk hg)

private lemma fderiv_adjoint_apply {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {f : E → F →L[ℂ] G} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).adjoint) x v = (fderiv ℝ f x v).adjoint := by
  have h := (adjointCLM (F := F) (G := G)).hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ ((adjointCLM (F := F) (G := G)) ∘ f) x v = _
  rw [h.fderiv]; rfl

private lemma hasFDerivAt_comp_clm {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {f : E → G →L[ℂ] K} {g : E → F →L[ℂ] G} {f' : E →L[ℝ] (G →L[ℂ] K)}
    {g' : E →L[ℝ] (F →L[ℂ] G)} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ D : E →L[ℝ] (F →L[ℂ] K), HasFDerivAt (fun y ↦ f y ∘L g y) D x ∧
      ∀ v : E, D v = f' v ∘L g x + f x ∘L g' v := by
  let B := compBilinCLM (F := F) (G := G) (K := K)
  have hcomp : HasFDerivAt (fun y ↦ f y ∘L g y)
      (B.isBoundedBilinearMap.deriv (f x, g x) ∘L f'.prod g') x := by
    simpa [Function.comp_def, B, compBilinCLM] using
      (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine ⟨B.isBoundedBilinearMap.deriv (f x, g x) ∘L f'.prod g', hcomp, fun v ↦ ?_⟩
  ext ξ; simp [B, compBilinCLM, add_comm]

private lemma fderiv_comp_clm_apply {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {f : E → G →L[ℂ] K} {g : E → F →L[ℂ] G} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y ∘L g y) x v = fderiv ℝ f x v ∘L g x + f x ∘L fderiv ℝ g x v := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_comp_clm hf.hasFDerivAt hg.hasFDerivAt
  rw [hD.fderiv, hDv v]

private lemma fderiv_proj_self_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : E → H →L[ℂ] H} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hP_diff : DifferentiableAt ℝ P x) (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (v : E) :
    (fderiv ℝ P x v).adjoint = fderiv ℝ P x v := by
  have hev : (fun y ↦ (P y).adjoint) =ᶠ[𝓝 x] P :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      have := hP_sa y hy
      rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
  rw [← fderiv_adjoint_apply hP_diff v, hev.fderiv_eq]

private lemma fderiv_proj_idempotent_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : E → H →L[ℂ] H} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hP_diff : DifferentiableAt ℝ P x) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y) (v : E) :
    fderiv ℝ P x v ∘L P x + P x ∘L fderiv ℝ P x v = fderiv ℝ P x v := by
  have hev : (fun y ↦ P y ∘L P y) =ᶠ[𝓝 x] P :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hP_idem y hy
  rw [← fderiv_comp_clm_apply hP_diff hP_diff v, hev.fderiv_eq]

private lemma proj_comp_fderiv_proj_comp_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : E → H →L[ℂ] H} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hP_diff : DifferentiableAt ℝ P x) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y) (v : E) :
    P x ∘L fderiv ℝ P x v ∘L P x = 0 := by
  have h1 := fderiv_proj_idempotent_eq hU hx hP_diff hP_idem v
  have h2 := congrArg (fun T ↦ P x ∘L T ∘L P x) h1
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_assoc, hP_idem x hx] at h2
  have h3 : P x ∘L fderiv ℝ P x v ∘L P x + P x ∘L fderiv ℝ P x v ∘L P x =
      P x ∘L fderiv ℝ P x v ∘L P x := by
    simpa [← ContinuousLinearMap.comp_assoc, hP_idem x hx] using h2
  have h4 := sub_eq_zero.mpr h3
  simpa using h4

private lemma trace_unitary_conj {m : ℕ} (U T : FiberSpace m →L[ℂ] FiberSpace m)
    (hU : U ∘L U.adjoint = 1) :
    LinearMap.trace ℂ (FiberSpace m) (U.adjoint ∘L T ∘L U).toLinearMap =
      LinearMap.trace ℂ (FiberSpace m) T.toLinearMap := by
  have h1 : (U.adjoint ∘L T ∘L U).toLinearMap =
      U.adjoint.toLinearMap * (T.toLinearMap * U.toLinearMap) := LinearMap.ext fun _ ↦ rfl
  rw [h1, LinearMap.trace_mul_comm, mul_assoc]
  have h2 : U.toLinearMap * U.adjoint.toLinearMap = 1 :=
    LinearMap.ext fun ξ ↦ congrArg (fun S : FiberSpace m →L[ℂ] FiberSpace m ↦ S ξ) hU
  rw [h2, mul_one]

private lemma det_unitary_conj {m : ℕ} (U T : FiberSpace m →L[ℂ] FiberSpace m)
    (hU : U.adjoint ∘L U = 1) :
    LinearMap.det (U.adjoint ∘L T ∘L U).toLinearMap = LinearMap.det T.toLinearMap := by
  have h1 : (U.adjoint ∘L T ∘L U).toLinearMap =
      U.adjoint.toLinearMap * (T.toLinearMap * U.toLinearMap) := LinearMap.ext fun _ ↦ rfl
  rw [h1, map_mul, map_mul, mul_left_comm, ← map_mul]
  have h2 : U.adjoint.toLinearMap * U.toLinearMap = 1 :=
    LinearMap.ext fun ξ ↦ congrArg (fun S : FiberSpace m →L[ℂ] FiberSpace m ↦ S ξ) hU
  rw [h2, map_one, mul_one]

private lemma spectrum_unitary_conj {m : ℕ} (U T : FiberSpace m →L[ℂ] FiberSpace m)
    (hU : U.adjoint ∘L U = 1 ∧ U ∘L U.adjoint = 1) :
    spectrum ℂ (U.adjoint ∘L T ∘L U) = spectrum ℂ T := by
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  let u : (FiberSpace m →L[ℂ] FiberSpace m)ˣ := ⟨U, U.adjoint, hU.2, hU.1⟩
  have hconj : algebraMap ℂ (FiberSpace m →L[ℂ] FiberSpace m) μ - U.adjoint ∘L T ∘L U =
      (u⁻¹ : (FiberSpace m →L[ℂ] FiberSpace m)ˣ) *
        (algebraMap ℂ (FiberSpace m →L[ℂ] FiberSpace m) μ - T) * u := by
    change algebraMap ℂ _ μ - U.adjoint * (T * U) =
      U.adjoint * (algebraMap ℂ _ μ - T) * U
    have hUU : U.adjoint * U = 1 := hU.1
    rw [mul_sub, sub_mul, mul_assoc, Algebra.commutes μ U, ← mul_assoc U.adjoint U, hUU, one_mul,
      mul_assoc]
  rw [hconj, IsUnit.mul_right_iff u.isUnit, IsUnit.mul_left_iff u⁻¹.isUnit]

private lemma eq_adjoint_conj_of_frame_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
    {Ψ : FiberSpace m →L[ℂ] H} {g U U' g₀ : FiberSpace m →L[ℂ] FiberSpace m}
    (hΨ : Ψ.adjoint ∘L Ψ = 1) (hg : g.adjoint ∘L g = 1)
    (h : Ψ ∘L g ∘L U' = Ψ ∘L U ∘L g₀) :
    U' = g.adjoint ∘L U ∘L g₀ := by
  have h1 := congrArg (fun T ↦ Ψ.adjoint ∘L T) h
  simp only [← ContinuousLinearMap.comp_assoc, hΨ,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
    ContinuousLinearMap.id_comp] at h1
  have h2 := congrArg (fun T ↦ g.adjoint ∘L T) h1
  simp only [← ContinuousLinearMap.comp_assoc, hg,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
    ContinuousLinearMap.id_comp] at h2
  simpa [ContinuousLinearMap.comp_assoc] using h2

private lemma hasDerivAt_comp_clm_real {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {f : ℝ → G →L[ℂ] K} {g : ℝ → F →L[ℂ] G} {f' : G →L[ℂ] K} {g' : F →L[ℂ] G} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ∘L g s) (f' ∘L g t + f t ∘L g') t := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_comp_clm hf.hasFDerivAt hg.hasFDerivAt
  have hd : HasDerivAt (fun s ↦ f s ∘L g s) (D 1) t := hD.hasDerivAt
  have hval : D 1 = f' ∘L g t + f t ∘L g' := by rw [hDv 1]; simp
  rwa [hval] at hd

private lemma hasDerivAt_adjoint_real {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {f : ℝ → F →L[ℂ] G} {f' : F →L[ℂ] G} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).adjoint) f'.adjoint t := by
  have h := ((adjointCLM (F := F) (G := G)).hasFDerivAt.comp t hf.hasFDerivAt).hasDerivAt
  have hval : ((adjointCLM (F := F) (G := G)) ∘L ContinuousLinearMap.toSpanSingleton ℝ f') 1 =
      f'.adjoint := by
    simp [adjointCLM]
  rw [hval] at h
  exact h

private lemma hasDerivAt_clm_apply_real {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℝ → F →L[ℂ] G} {s : ℝ → F}
    {f' : F →L[ℂ] G} {s' : F} {t : ℝ} (hf : HasDerivAt f f' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun r ↦ f r (s r)) (f' (s t) + f t s') t := by
  let R : (F →L[ℂ] G) →L[ℝ] (F →L[ℝ] G) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F G ℝ ℝ).toContinuousLinearMap
  have h := ((R.hasFDerivAt.comp t hf.hasFDerivAt).clm_apply hs.hasFDerivAt).hasDerivAt
  simpa [R, add_comm] using h

private lemma dysonSeriesLeft_adjoint_eq_dysonSeries_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ → H →L[ℂ] H} (hp : Continuous p)
    (hskew : ∀ t, (p t).adjoint = -p t) (t : ℝ) :
    (TauCeti.dysonSeriesLeft p t).adjoint = TauCeti.dysonSeries (-p) t := by
  have hderiv : ∀ s, HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft p r).adjoint)
      ((TauCeti.dysonSeriesLeft p s).adjoint * (-p s)) s := by
    intro s
    refine (hasDerivAt_adjoint_real (TauCeti.hasDerivAt_dysonSeriesLeft hp s)).congr_deriv ?_
    change (p s ∘L TauCeti.dysonSeriesLeft p s).adjoint =
      (TauCeti.dysonSeriesLeft p s).adjoint ∘L (-p s)
    rw [ContinuousLinearMap.adjoint_comp, hskew s]
  simpa [TauCeti.dysonSeriesLeft_zero, adjoint_one_eq] using
    TauCeti.eq_mul_dysonSeries hp.neg hderiv t

private lemma dysonSeriesLeft_unitary_of_skewAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ → H →L[ℂ] H} (hp : Continuous p)
    (hskew : ∀ t, (p t).adjoint = -p t) (t : ℝ) :
    (TauCeti.dysonSeriesLeft p t).adjoint ∘L TauCeti.dysonSeriesLeft p t = 1 ∧
      TauCeti.dysonSeriesLeft p t ∘L (TauCeti.dysonSeriesLeft p t).adjoint = 1 := by
  rw [dysonSeriesLeft_adjoint_eq_dysonSeries_neg hp hskew t]
  exact ⟨TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hp t,
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t⟩

private lemma eq_dysonSeriesLeft_apply_complex {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {p : ℝ → H →L[ℂ] H} (hp : Continuous p) {w : ℝ → H}
    (hw : ∀ t, HasDerivAt w (p t (w t)) t) (t : ℝ) :
    w t = TauCeti.dysonSeriesLeft p t (w 0) := by
  have hd : ∀ s, HasDerivAt (fun r ↦ TauCeti.dysonSeries (-p) r (w r)) 0 s := by
    intro s
    refine (hasDerivAt_clm_apply_real (TauCeti.hasDerivAt_dysonSeries hp.neg s)
      (hw s)).congr_deriv ?_
    change (TauCeti.dysonSeries (-p) s ∘L (-p s)) (w s) +
      TauCeti.dysonSeries (-p) s (p s (w s)) = 0
    simp
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv)
  have heq : TauCeti.dysonSeries (-p) t (w t) = w 0 := by
    simpa [TauCeti.dysonSeries_zero] using hconst t 0
  have hmul := congrArg (fun x ↦ TauCeti.dysonSeriesLeft p t x) heq
  have hinv := congrArg (fun T : H →L[ℂ] H ↦ T (w t))
    (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t)
  simpa [ContinuousLinearMap.mul_def] using hinv.symm.trans hmul

end Helpers

/-! ## Intrinsic Kato Parallel Transport and Holonomy -/

section KatoTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Kato generator `K(t) = [dP(γ'(t)), P(γ(t))] = dP(γ'(t)) P(γ(t)) - P(γ(t)) dP(γ'(t))`
along a curve `γ : ℝ → E`. -/
noncomputable def katoGenerator (P : E → H →L[ℂ] H) (γ : ℝ → E) (t : ℝ) : H →L[ℂ] H :=
  fderiv ℝ P (γ t) (deriv γ t) ∘L P (γ t) - P (γ t) ∘L fderiv ℝ P (γ t) (deriv γ t)

theorem katoGenerator_def (P : E → H →L[ℂ] H) (γ : ℝ → E) (t : ℝ) :
    katoGenerator P γ t =
      fderiv ℝ P (γ t) (deriv γ t) ∘L P (γ t) - P (γ t) ∘L fderiv ℝ P (γ t) (deriv γ t) := by
  rfl

/-- The intrinsic Kato parallel-transport propagator `W(t)` solving `W'(t) = K(t) W(t)` with
`W(0) = 1`. -/
noncomputable def katoTransport (P : E → H →L[ℂ] H) (γ : ℝ → E) (t : ℝ) : H →L[ℂ] H :=
  TauCeti.dysonSeriesLeft (katoGenerator P γ) t

theorem katoTransport_def (P : E → H →L[ℂ] H) (γ : ℝ → E) (t : ℝ) :
    katoTransport P γ t = TauCeti.dysonSeriesLeft (katoGenerator P γ) t := by
  rfl

@[simp]
theorem katoTransport_zero (P : E → H →L[ℂ] H) (γ : ℝ → E) :
    katoTransport P γ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero (katoGenerator P γ)

private lemma continuous_fderiv_comp_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} {γ : ℝ → E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    Continuous (fun t ↦ fderiv ℝ f (γ t) (deriv γ t)) := by
  have hfd_cont : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn
  exact (hfd_cont.comp_continuous hγ.continuous hγU).clm_apply (hγ.continuous_deriv le_rfl)

private lemma continuous_katoGenerator {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    Continuous (katoGenerator P γ) := by
  have hPγ : Continuous (fun t ↦ P (γ t)) := hP.continuousOn.comp_continuous hγ.continuous hγU
  have hdP := continuous_fderiv_comp_curve hU hP hγ hγU
  change Continuous (fun t ↦ fderiv ℝ P (γ t) (deriv γ t) * P (γ t) -
    P (γ t) * fderiv ℝ P (γ t) (deriv γ t))
  exact (hdP.mul hPγ).sub (hPγ.mul hdP)

variable [CompleteSpace H]

private lemma katoGenerator_skewAdjoint {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y))
    (hγU : ∀ t, γ t ∈ U) (t : ℝ) :
    (katoGenerator P γ t).adjoint = -katoGenerator P γ t := by
  have hP_diff : DifferentiableAt ℝ P (γ t) :=
    (hP.contDiffAt (hU.mem_nhds (hγU t))).differentiableAt (by decide)
  have hPt : (P (γ t)).adjoint = P (γ t) := by
    have := hP_sa (γ t) (hγU t)
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
  have hdPt := fderiv_proj_self_adjoint hU (hγU t) hP_diff hP_sa (deriv γ t)
  rw [katoGenerator_def, map_sub, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, hPt, hdPt, neg_sub]

/-- Derivative of the Kato propagator: `W'(t) = K(t) W(t)`. -/
theorem hasDerivAt_katoTransport {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    (t : ℝ) :
    HasDerivAt (katoTransport P γ) (katoGenerator P γ t ∘L katoTransport P γ t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_katoGenerator hU hP hγ hγU) t

/-- Unitarity of the Kato propagator: `W(t)* W(t) = 1` and `W(t) W(t)* = 1`. -/
theorem katoTransport_unitary {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y))
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (t : ℝ) :
    (katoTransport P γ t).adjoint ∘L katoTransport P γ t = 1 ∧
      katoTransport P γ t ∘L (katoTransport P γ t).adjoint = 1 :=
  dysonSeriesLeft_unitary_of_skewAdjoint (continuous_katoGenerator hU hP hγ hγU)
    (katoGenerator_skewAdjoint hU hP hP_sa hγU) t

/-- Intertwining property of Kato transport: `W(t) P(γ(0)) = P(γ(t)) W(t)`. -/
theorem katoTransport_intertwine {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (t : ℝ) :
    katoTransport P γ t ∘L P (γ 0) = P (γ t) ∘L katoTransport P γ t := by
  have hK := continuous_katoGenerator hU hP hγ hγU
  have hderiv : ∀ s, HasDerivAt (fun r ↦ P (γ r) ∘L katoTransport P γ r)
      (katoGenerator P γ s * (P (γ s) ∘L katoTransport P γ s)) s := by
    intro s
    have hP_diff : DifferentiableAt ℝ P (γ s) :=
      (hP.contDiffAt (hU.mem_nhds (hγU s))).differentiableAt (by decide)
    have hγ_diff : DifferentiableAt ℝ γ s := hγ.differentiable one_ne_zero s
    have hPγ : HasDerivAt (fun r ↦ P (γ r)) (fderiv ℝ P (γ s) (deriv γ s)) s :=
      hP_diff.hasFDerivAt.comp_hasDerivAt s hγ_diff.hasDerivAt
    refine (hasDerivAt_comp_clm_real hPγ (hasDerivAt_katoTransport hU hP hγ hγU s)).congr_deriv ?_
    have hidem := fderiv_proj_idempotent_eq hU (hγU s) hP_diff hP_idem (deriv γ s)
    have hzero := proj_comp_fderiv_proj_comp_proj hU (hγU s) hP_diff hP_idem (deriv γ s)
    have hcomm : fderiv ℝ P (γ s) (deriv γ s) + P (γ s) ∘L katoGenerator P γ s =
        katoGenerator P γ s ∘L P (γ s) := by
      rw [katoGenerator_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hP_idem _ (hγU s),
        ← ContinuousLinearMap.comp_assoc (P (γ s)) (P (γ s)), hP_idem _ (hγU s), hzero,
        zero_sub, sub_zero, ← sub_eq_add_neg]
      exact (eq_sub_of_add_eq hidem).symm
    calc fderiv ℝ P (γ s) (deriv γ s) ∘L katoTransport P γ s +
          P (γ s) ∘L (katoGenerator P γ s ∘L katoTransport P γ s)
        = (fderiv ℝ P (γ s) (deriv γ s) + P (γ s) ∘L katoGenerator P γ s) ∘L
            katoTransport P γ s := by
            rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
      _ = katoGenerator P γ s * (P (γ s) ∘L katoTransport P γ s) := by
            rw [hcomm]; simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have heq : P (γ t) ∘L katoTransport P γ t =
      katoTransport P γ t ∘L (P (γ 0) ∘L katoTransport P γ 0) :=
    TauCeti.eq_dysonSeriesLeft_mul hK hderiv t
  rw [katoTransport_zero,
    show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.comp_id] at heq
  exact heq.symm

/-- For any initial vector `v₀ ∈ Im P(γ(0))`, the transported section `s(t) = W(t) v₀` remains in
`Im P(γ(t))` and is parallel: `P(γ(t)) s'(t) = 0`. -/
theorem katoTransport_isParallel {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    {v₀ : H} (hv₀ : v₀ ∈ LinearMap.range (P (γ 0)).toLinearMap) (t : ℝ) :
    P (γ t) (katoTransport P γ t v₀) = katoTransport P γ t v₀ ∧
      P (γ t) (deriv (fun r ↦ katoTransport P γ r v₀) t) = 0 := by
  rcases hv₀ with ⟨u₀, hu₀⟩
  change P (γ 0) u₀ = v₀ at hu₀
  have hPv₀ : P (γ 0) v₀ = v₀ := by
    rw [← hu₀]
    exact congrArg (fun T : H →L[ℂ] H ↦ T u₀) (hP_idem _ (hγU 0))
  have hmem : P (γ t) (katoTransport P γ t v₀) = katoTransport P γ t v₀ := by
    have hint := congrArg (fun T : H →L[ℂ] H ↦ T v₀)
      (katoTransport_intertwine hU hP hP_idem hγ hγU t)
    simpa [hPv₀] using hint.symm
  refine ⟨hmem, ?_⟩
  have hs : HasDerivAt (fun r ↦ katoTransport P γ r v₀)
      (katoGenerator P γ t (katoTransport P γ t v₀)) t := by
    simpa using hasDerivAt_clm_apply_real (hasDerivAt_katoTransport hU hP hγ hγU t)
      (hasDerivAt_const t v₀)
  rw [hs.deriv, katoGenerator_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hmem]
  have hPP : P (γ t) (P (γ t) (fderiv ℝ P (γ t) (deriv γ t) (katoTransport P γ t v₀))) =
      P (γ t) (fderiv ℝ P (γ t) (deriv γ t) (katoTransport P γ t v₀)) :=
    congrArg (fun T : H →L[ℂ] H ↦ T _) (hP_idem _ (hγU t))
  rw [hPP, sub_self]

/-- Uniqueness of parallel transport: any differentiable section `s(t) ∈ Im P(γ(t))` satisfying
`P(γ(t)) s'(t) = 0` for all `t` is given by `s(t) = W(t) s(0)`. -/
theorem eq_katoTransport_of_isParallel {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) {s : ℝ → H}
    (hs_diff : ∀ t, DifferentiableAt ℝ s t) (hs_mem : ∀ t, P (γ t) (s t) = s t)
    (hs_par : ∀ t, P (γ t) (deriv s t) = 0) (t : ℝ) :
    s t = katoTransport P γ t (s 0) := by
  refine eq_dysonSeriesLeft_apply_complex (continuous_katoGenerator hU hP hγ hγU) (fun r ↦ ?_) t
  have hP_diff : DifferentiableAt ℝ P (γ r) :=
    (hP.contDiffAt (hU.mem_nhds (hγU r))).differentiableAt (by decide)
  have hγ_diff : DifferentiableAt ℝ γ r := hγ.differentiable one_ne_zero r
  have hPγ : HasDerivAt (fun q ↦ P (γ q)) (fderiv ℝ P (γ r) (deriv γ r)) r :=
    hP_diff.hasFDerivAt.comp_hasDerivAt r hγ_diff.hasDerivAt
  have hprod := hasDerivAt_clm_apply_real hPγ (hs_diff r).hasDerivAt
  rw [show (fun q ↦ P (γ q) (s q)) = s from funext hs_mem] at hprod
  have hderiv_eq : fderiv ℝ P (γ r) (deriv γ r) (s r) = deriv s r := by
    have h := hprod.deriv
    rw [hs_par r, add_zero] at h
    exact h.symm
  have hzero := congrArg (fun T : H →L[ℂ] H ↦ T (s r))
    (proj_comp_fderiv_proj_comp_proj hU (hγU r) hP_diff hP_idem (deriv γ r))
  have hKsr : katoGenerator P γ r (s r) = deriv s r := by
    rw [katoGenerator_def]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hs_mem r]
    have h2 : P (γ r) (fderiv ℝ P (γ r) (deriv γ r) (s r)) = 0 := by simpa [hs_mem r] using hzero
    rw [h2, sub_zero, hderiv_eq]
  rw [hKsr]
  exact (hs_diff r).hasDerivAt

private lemma norm_apply_eq_of_unitary {U : H →L[ℂ] H} (hU : U.adjoint ∘L U = 1) (v : H) :
    ‖U v‖ = ‖v‖ := by
  have hsq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : (‖U v‖ ^ 2 : ℂ) = inner ℂ (U v) (U v) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : (‖v‖ ^ 2 : ℂ) = inner ℂ v v := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h3 : inner ℂ (U v) (U v) = inner ℂ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      simpa using congrArg (inner ℂ v) (congrArg (fun T : H →L[ℂ] H ↦ T v) hU)
    exact_mod_cast (h1.trans h3).trans h2.symm
  nlinarith [norm_nonneg (U v), norm_nonneg v]

/-- Parallel transport along a `C¹` curve `γ` restricted to the zero-mode fibers, as a complex
linear isometry `Π_γ : Im P(γ(0)) →ₗᵢ[ℂ] Im P(γ(1))`. -/
noncomputable def parallelTransport {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U)
    (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    LinearMap.range (P (γ 0)).toLinearMap →ₗᵢ[ℂ] LinearMap.range (P (γ 1)).toLinearMap where
  toFun v :=
    ⟨katoTransport P γ 1 v.1, by
      rcases v.2 with ⟨u, hu⟩
      change P (γ 0) u = v.1 at hu
      refine ⟨katoTransport P γ 1 u, ?_⟩
      change P (γ 1) (katoTransport P γ 1 u) = katoTransport P γ 1 v.1
      rw [← hu]
      exact (congrArg (fun T : H →L[ℂ] H ↦ T u)
        (katoTransport_intertwine hU hP hP_idem hγ hγU 1)).symm⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' v := norm_apply_eq_of_unitary (katoTransport_unitary hU hP hP_sa hγ hγU 1).1 v.1

@[simp]
theorem parallelTransport_apply {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U)
    (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    (v : LinearMap.range (P (γ 0)).toLinearMap) :
    ((parallelTransport hU hP hP_sa hP_idem hγ hγU v : LinearMap.range (P (γ 1)).toLinearMap) :
      H) = katoTransport P γ 1 v.1 := by
  rfl

/-- Intrinsic holonomy along a closed `C¹` loop `γ` (`γ(0) = γ(1)`), as a unitary operator
`U_γ : Im P(γ(0)) ≃ₗᵢ[ℂ] Im P(γ(0))`. -/
noncomputable def holonomy {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U)
    (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (hclosed : γ 0 = γ 1) :
    LinearMap.range (P (γ 0)).toLinearMap ≃ₗᵢ[ℂ] LinearMap.range (P (γ 0)).toLinearMap where
  toFun v :=
    ⟨katoTransport P γ 1 v.1, by
      rcases v.2 with ⟨u, hu⟩
      change P (γ 0) u = v.1 at hu
      refine ⟨katoTransport P γ 1 u, ?_⟩
      change P (γ 0) (katoTransport P γ 1 u) = katoTransport P γ 1 v.1
      have hint := katoTransport_intertwine hU hP hP_idem hγ hγU 1
      rw [← hclosed] at hint
      rw [← hu]
      exact (congrArg (fun T : H →L[ℂ] H ↦ T u) hint).symm⟩
  invFun v :=
    ⟨(katoTransport P γ 1).adjoint v.1, by
      rcases v.2 with ⟨u, hu⟩
      change P (γ 0) u = v.1 at hu
      have hunit := katoTransport_unitary hU hP hP_sa hγ hγU 1
      have hint := katoTransport_intertwine hU hP hP_idem hγ hγU 1
      rw [← hclosed] at hint
      have hint_adj : (katoTransport P γ 1).adjoint ∘L P (γ 0) =
          P (γ 0) ∘L (katoTransport P γ 1).adjoint := by
        have h := congrArg (fun T ↦ (katoTransport P γ 1).adjoint ∘L T ∘L
          (katoTransport P γ 1).adjoint) hint.symm
        simp only [← ContinuousLinearMap.comp_assoc, hunit.1,
          show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          ContinuousLinearMap.id_comp] at h
        simpa only [ContinuousLinearMap.comp_assoc, hunit.2,
          show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          ContinuousLinearMap.comp_id] using h
      refine ⟨(katoTransport P γ 1).adjoint u, ?_⟩
      change P (γ 0) ((katoTransport P γ 1).adjoint u) = (katoTransport P γ 1).adjoint v.1
      rw [← hu]
      exact (congrArg (fun T : H →L[ℂ] H ↦ T u) hint_adj).symm⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by
    ext
    exact congrArg (fun T : H →L[ℂ] H ↦ T v.1) (katoTransport_unitary hU hP hP_sa hγ hγU 1).1
  right_inv v := by
    ext
    exact congrArg (fun T : H →L[ℂ] H ↦ T v.1) (katoTransport_unitary hU hP hP_sa hγ hγU 1).2
  norm_map' v := norm_apply_eq_of_unitary (katoTransport_unitary hU hP hP_sa hγ hγU 1).1 v.1

@[simp]
theorem holonomy_apply {P : E → H →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U)
    (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (hclosed : γ 0 = γ 1)
    (v : LinearMap.range (P (γ 0)).toLinearMap) :
    ((holonomy hU hP hP_sa hP_idem hγ hγU hclosed v :
      LinearMap.range (P (γ 0)).toLinearMap) : H) = katoTransport P γ 1 v.1 := by
  rfl

end KatoTransport

/-! ## Frame Parallel Transport, Path-Ordered Exponential, and Holonomy -/

section FrameTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Frame parallel transport `U(t) = P exp(-∫₀ᵗ A(γ'(s)) ds)` solving `U'(t) = -A(γ'(t)) U(t)`
with `U(0) = 1`. -/
noncomputable def frameTransport {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (γ : ℝ → E) (t : ℝ) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  TauCeti.dysonSeriesLeft (fun s ↦ -berryConnection Ψ (γ s) (deriv γ s)) t

theorem frameTransport_def {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (γ : ℝ → E) (t : ℝ) :
    frameTransport Ψ γ t =
      TauCeti.dysonSeriesLeft (fun s ↦ -berryConnection Ψ (γ s) (deriv γ s)) t := by
  rfl

/-- Frame holonomy `U_γ = P exp(-∫₀¹ A(γ'(s)) ds)` along a curve `γ`. -/
noncomputable def frameHolonomy {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (γ : ℝ → E) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  frameTransport Ψ γ 1

theorem frameHolonomy_def {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (γ : ℝ → E) :
    frameHolonomy Ψ γ = frameTransport Ψ γ 1 := by
  rfl

@[simp]
theorem frameTransport_zero {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (γ : ℝ → E) :
    frameTransport Ψ γ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- Regularity of the underlying projection `P = Ψ Ψ*` from a `C^r` local orthonormal frame. -/
theorem LocalOrthonormalFrame.contDiffOn_proj {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    {r : WithTop ℕ∞} (Ψ : LocalOrthonormalFrame P U m) (hΨ : ContDiffOn ℝ r Ψ.frame U) :
    ContDiffOn ℝ r P U := by
  have hAdj : ContDiffOn ℝ r (fun y ↦ (Ψ.frame y).adjoint) U :=
    (adjointCLM (F := FiberSpace m) (G := H)).contDiff.comp_contDiffOn hΨ
  exact (contDiffOn_comp_clm hΨ hAdj).congr fun y hy ↦ (Ψ.self_comp_adjoint y hy).symm

private lemma continuous_neg_berryConnection_comp {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H}
    {U : Set E} {γ : ℝ → E} (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    Continuous (fun s ↦ -berryConnection Ψ (γ s) (deriv γ s)) := by
  have hΨadj : Continuous (fun s ↦ (Ψ (γ s)).adjoint) :=
    (adjointCLM (F := FiberSpace m) (G := H)).continuous.comp
      (hΨ.continuousOn.comp_continuous hγ.continuous hγU)
  have hdΨ := continuous_fderiv_comp_curve hU hΨ hγ hγU
  have hcomp : Continuous (fun s ↦ (Ψ (γ s)).adjoint ∘L fderiv ℝ Ψ (γ s) (deriv γ s)) :=
    let B := compBilinCLM (F := FiberSpace m) (G := H) (K := FiberSpace m)
    B.isBoundedBilinearMap.continuous.comp (hΨadj.prodMk hdΨ)
  have heq : (fun s ↦ -berryConnection Ψ (γ s) (deriv γ s)) =
      fun s ↦ -((Ψ (γ s)).adjoint ∘L fderiv ℝ Ψ (γ s) (deriv γ s)) :=
    funext fun s ↦ by rw [berryConnection_def]
  rw [heq]
  exact hcomp.neg

/-- Matrix ODE for frame transport: `U'(t) = -A(γ'(t)) U(t)`. -/
theorem hasDerivAt_frameTransport {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    (t : ℝ) :
    HasDerivAt (frameTransport Ψ γ)
      ((-berryConnection Ψ (γ t) (deriv γ t)) ∘L frameTransport Ψ γ t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_neg_berryConnection_comp hU hΨ hγ hγU) t

/-- Vector ODE for frame parallel transport: `d/dt (U(t) ξ₀) = -A(γ'(t)) (U(t) ξ₀)`. -/
theorem hasDerivAt_frameTransport_apply {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {U : Set E}
    {γ : ℝ → E} (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) (hγ : ContDiff ℝ 1 γ)
    (hγU : ∀ t, γ t ∈ U) (ξ₀ : FiberSpace m) (t : ℝ) :
    HasDerivAt (fun r ↦ frameTransport Ψ γ r ξ₀)
      (-(berryConnection Ψ (γ t) (deriv γ t) (frameTransport Ψ γ t ξ₀))) t := by
  simpa using hasDerivAt_clm_apply_real (hasDerivAt_frameTransport hU hΨ hγ hγU t)
    (hasDerivAt_const t ξ₀)

/-- Parallel-transport equation in a local frame: `dξ/dt + A(γ'(t)) ξ(t) = 0`. -/
theorem frameTransport_parallel_eq {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    (ξ₀ : FiberSpace m) (t : ℝ) :
    deriv (fun r ↦ frameTransport Ψ γ r ξ₀) t +
      berryConnection Ψ (γ t) (deriv γ t) (frameTransport Ψ γ t ξ₀) = 0 := by
  rw [(hasDerivAt_frameTransport_apply hU hΨ hγ hγU ξ₀ t).deriv, neg_add_cancel]

/-- Uniqueness of solutions to the frame parallel-transport ODE `dξ/dt + A(γ'(t)) ξ(t) = 0`. -/
theorem eq_frameTransport_apply {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {U : Set E} {γ : ℝ → E}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U)
    {ξ : ℝ → FiberSpace m}
    (hξ : ∀ t, HasDerivAt ξ (-(berryConnection Ψ (γ t) (deriv γ t) (ξ t))) t) (t : ℝ) :
    ξ t = frameTransport Ψ γ t (ξ 0) :=
  eq_dysonSeriesLeft_apply_complex (continuous_neg_berryConnection_comp hU hΨ hγ hγU)
    (fun s ↦ by simpa using hξ s) t

/-- Unitarity of frame parallel transport: `U(t)* U(t) = 1` and `U(t) U(t)* = 1`. -/
theorem frameTransport_unitary {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (t : ℝ) :
    (frameTransport Ψ.frame γ t).adjoint ∘L frameTransport Ψ.frame γ t = 1 ∧
      frameTransport Ψ.frame γ t ∘L (frameTransport Ψ.frame γ t).adjoint = 1 := by
  refine dysonSeriesLeft_unitary_of_skewAdjoint
    (continuous_neg_berryConnection_comp hU hΨ hγ hγU) (fun s ↦ ?_) t
  have hΨ_diff : DifferentiableAt ℝ Ψ.frame (γ s) :=
    (hΨ.contDiffAt (hU.mem_nhds (hγU s))).differentiableAt (by decide)
  rw [map_neg, berryConnection_adjoint_eq_neg Ψ hU (hγU s) hΨ_diff (deriv γ s)]

/-- Frame–intrinsic equivalence of parallel transport: `W(t) Ψ(γ(0)) = Ψ(γ(t)) U(t)`. -/
theorem katoTransport_comp_frame {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (t : ℝ) :
    katoTransport P γ t ∘L Ψ.frame (γ 0) = Ψ.frame (γ t) ∘L frameTransport Ψ.frame γ t := by
  have hP := Ψ.contDiffOn_proj hΨ
  have hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y) := fun y hy ↦ Ψ.isSelfAdjoint_proj hy
  have hF_deriv : ∀ s, HasDerivAt (fun r ↦ Ψ.frame (γ r) ∘L frameTransport Ψ.frame γ r)
      (katoGenerator P γ s ∘L (Ψ.frame (γ s) ∘L frameTransport Ψ.frame γ s)) s := by
    intro s
    have hΨ_diff : DifferentiableAt ℝ Ψ.frame (γ s) :=
      (hΨ.contDiffAt (hU.mem_nhds (hγU s))).differentiableAt (by decide)
    have hAdj_diff : DifferentiableAt ℝ (fun y ↦ (Ψ.frame y).adjoint) (γ s) :=
      (contDiffAt_adjoint_clm (hΨ.contDiffAt (hU.mem_nhds (hγU s)))).differentiableAt (by decide)
    have hγ_diff : DifferentiableAt ℝ γ s := hγ.differentiable one_ne_zero s
    have hΨγ : HasDerivAt (fun r ↦ Ψ.frame (γ r)) (fderiv ℝ Ψ.frame (γ s) (deriv γ s)) s :=
      hΨ_diff.hasFDerivAt.comp_hasDerivAt s hγ_diff.hasDerivAt
    refine (hasDerivAt_comp_clm_real hΨγ (hasDerivAt_frameTransport hU hΨ hγ hγU s)).congr_deriv ?_
    have hP_ev : (fun y ↦ Ψ.frame y ∘L (Ψ.frame y).adjoint) =ᶠ[𝓝 (γ s)] P :=
      Filter.eventually_of_mem (hU.mem_nhds (hγU s)) fun y hy ↦ Ψ.self_comp_adjoint y hy
    have hdP : fderiv ℝ P (γ s) (deriv γ s) =
        fderiv ℝ Ψ.frame (γ s) (deriv γ s) ∘L (Ψ.frame (γ s)).adjoint +
          Ψ.frame (γ s) ∘L (fderiv ℝ Ψ.frame (γ s) (deriv γ s)).adjoint := by
      rw [← hP_ev.fderiv_eq, fderiv_comp_clm_apply hΨ_diff hAdj_diff (deriv γ s),
        fderiv_adjoint_apply hΨ_diff (deriv γ s)]
    have h1 : (fderiv ℝ Ψ.frame (γ s) (deriv γ s)).adjoint ∘L Ψ.frame (γ s) =
        -berryConnection Ψ.frame (γ s) (deriv γ s) := by
      rw [← berryConnection_adjoint_eq_neg Ψ hU (hγU s) hΨ_diff (deriv γ s), berryConnection_def,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hdPΨ : fderiv ℝ P (γ s) (deriv γ s) ∘L Ψ.frame (γ s) =
        fderiv ℝ Ψ.frame (γ s) (deriv γ s) -
          Ψ.frame (γ s) ∘L berryConnection Ψ.frame (γ s) (deriv γ s) := by
      rw [hdP, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self _ (hγU s),
        show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
        ContinuousLinearMap.comp_id, h1, ContinuousLinearMap.comp_neg, ← sub_eq_add_neg]
    have hP_hdPΨ : P (γ s) ∘L (fderiv ℝ Ψ.frame (γ s) (deriv γ s) -
        Ψ.frame (γ s) ∘L berryConnection Ψ.frame (γ s) (deriv γ s)) = 0 := by
      rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc (P (γ s)),
        Ψ.proj_comp_frame (hγU s), ← Ψ.self_comp_adjoint _ (hγU s),
        ContinuousLinearMap.comp_assoc, berryConnection_def, sub_self]
    have hKΨ : katoGenerator P γ s ∘L Ψ.frame (γ s) =
        fderiv ℝ Ψ.frame (γ s) (deriv γ s) -
          Ψ.frame (γ s) ∘L berryConnection Ψ.frame (γ s) (deriv γ s) := by
      rw [katoGenerator_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, Ψ.proj_comp_frame (hγU s), hdPΨ, hP_hdPΨ, sub_zero]
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ← sub_eq_add_neg,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.sub_comp, ← hKΨ,
      ContinuousLinearMap.comp_assoc]
  have hconst_deriv : ∀ s, HasDerivAt
      (fun r ↦ (katoTransport P γ r).adjoint ∘L (Ψ.frame (γ r) ∘L frameTransport Ψ.frame γ r))
      0 s := by
    intro s
    have hWadj : HasDerivAt (fun r ↦ (katoTransport P γ r).adjoint)
        ((katoTransport P γ s).adjoint ∘L (-katoGenerator P γ s)) s := by
      refine (hasDerivAt_adjoint_real (hasDerivAt_katoTransport hU hP hγ hγU s)).congr_deriv ?_
      rw [ContinuousLinearMap.adjoint_comp, katoGenerator_skewAdjoint hU hP hP_sa hγU s]
    refine (hasDerivAt_comp_clm_real hWadj (hF_deriv s)).congr_deriv ?_
    simp [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hconst_deriv s).differentiableAt)
    (fun s ↦ (hconst_deriv s).deriv)
  have heq : (katoTransport P γ t).adjoint ∘L (Ψ.frame (γ t) ∘L frameTransport Ψ.frame γ t) =
      Ψ.frame (γ 0) := by
    simpa [katoTransport_zero, frameTransport_zero,
      show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
      ContinuousLinearMap.adjoint_id] using hconst t 0
  have hmul := congrArg (fun T ↦ katoTransport P γ t ∘L T) heq
  rw [← ContinuousLinearMap.comp_assoc, (katoTransport_unitary hU hP hP_sa hγ hγU t).2,
    show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.id_comp] at hmul
  exact hmul.symm

/-- Fiber-level equivalence `Π_γ(Ψ(γ(0)) ξ₀) = Ψ(γ(1)) (U_γ ξ₀)`. -/
theorem parallelTransport_frame_apply {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) (ξ₀ : FiberSpace m) :
    ((parallelTransport hU (Ψ.contDiffOn_proj hΨ)
        (fun _ hy ↦ Ψ.isSelfAdjoint_proj hy) (fun _ hy ↦ Ψ.isIdempotent_proj hy) hγ hγU
        ⟨Ψ.frame (γ 0) ξ₀, Ψ.apply_mem_range (hγU 0) ξ₀⟩ :
        LinearMap.range (P (γ 1)).toLinearMap) : H) =
      Ψ.frame (γ 1) (frameHolonomy Ψ.frame γ ξ₀) := by
  rw [parallelTransport_apply, frameHolonomy_def]
  exact congrArg (fun T : FiberSpace m →L[ℂ] H ↦ T ξ₀)
    (katoTransport_comp_frame Ψ hU hΨ hγ hγU 1)

/-! ## Gauge Transformation & Gauge Invariants of Holonomy -/

/-- Gauge transformation law for frame parallel transport along a `C¹` curve:
`U'(t) = g(γ(t))* U(t) g(γ(0))`. -/
theorem frameTransport_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ s, γ s ∈ U) (t : ℝ) :
    frameTransport (Ψ.gaugeTransform g hg).frame γ t =
      (g (γ t)).adjoint ∘L frameTransport Ψ.frame γ t ∘L g (γ 0) := by
  have hΨ'_cd : ContDiffOn ℝ 1 (Ψ.gaugeTransform g hg).frame U := by
    have hfun : (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y :=
      funext (Ψ.gaugeTransform_frame g hg)
    rw [hfun]; exact contDiffOn_comp_clm hΨ hg_cd
  have h1 := katoTransport_comp_frame Ψ hU hΨ hγ hγU t
  have h2 := katoTransport_comp_frame (Ψ.gaugeTransform g hg) hU hΨ'_cd hγ hγU t
  simp only [LocalOrthonormalFrame.gaugeTransform_frame] at h2
  refine eq_adjoint_conj_of_frame_comp (Ψ.adjoint_comp_self _ (hγU t)) (hg _ (hγU t)).1 ?_
  calc Ψ.frame (γ t) ∘L g (γ t) ∘L frameTransport (Ψ.gaugeTransform g hg).frame γ t
      = (Ψ.frame (γ t) ∘L g (γ t)) ∘L frameTransport (Ψ.gaugeTransform g hg).frame γ t := by
          simp [ContinuousLinearMap.comp_assoc]
    _ = (katoTransport P γ t ∘L Ψ.frame (γ 0)) ∘L g (γ 0) := by
          rw [← h2]; simp [ContinuousLinearMap.comp_assoc]
    _ = Ψ.frame (γ t) ∘L frameTransport Ψ.frame γ t ∘L g (γ 0) := by
          rw [h1]; simp [ContinuousLinearMap.comp_assoc]

/-- Gauge transformation law for closed-loop holonomy (`γ(0) = γ(1)`):
`U'_γ = g(γ(0))* U_γ g(γ(0))`. -/
theorem frameHolonomy_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ s, γ s ∈ U) (hclosed : γ 0 = γ 1) :
    frameHolonomy (Ψ.gaugeTransform g hg).frame γ =
      (g (γ 0)).adjoint ∘L frameHolonomy Ψ.frame γ ∘L g (γ 0) := by
  rw [frameHolonomy_def, frameHolonomy_def,
    frameTransport_gaugeTransform Ψ g hg hU hΨ hg_cd hγ hγU 1, ← hclosed]

/-- Gauge invariance of `tr(U_γ)` for a closed `C¹` loop. -/
theorem trace_frameHolonomy_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ s, γ s ∈ U) (hclosed : γ 0 = γ 1) :
    LinearMap.trace ℂ (FiberSpace m)
        (frameHolonomy (Ψ.gaugeTransform g hg).frame γ).toLinearMap =
      LinearMap.trace ℂ (FiberSpace m) (frameHolonomy Ψ.frame γ).toLinearMap := by
  rw [frameHolonomy_gaugeTransform Ψ g hg hU hΨ hg_cd hγ hγU hclosed]
  exact trace_unitary_conj (g (γ 0)) _ (hg _ (hγU 0)).2

/-- Gauge invariance of `det(U_γ)` for a closed `C¹` loop. -/
theorem det_frameHolonomy_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ s, γ s ∈ U) (hclosed : γ 0 = γ 1) :
    LinearMap.det (frameHolonomy (Ψ.gaugeTransform g hg).frame γ).toLinearMap =
      LinearMap.det (frameHolonomy Ψ.frame γ).toLinearMap := by
  rw [frameHolonomy_gaugeTransform Ψ g hg hU hΨ hg_cd hγ hγU hclosed]
  exact det_unitary_conj (g (γ 0)) _ (hg _ (hγU 0)).1

/-- Gauge invariance of `Spec(U_γ)` for a closed `C¹` loop. -/
theorem spectrum_frameHolonomy_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ s, γ s ∈ U) (hclosed : γ 0 = γ 1) :
    spectrum ℂ (frameHolonomy (Ψ.gaugeTransform g hg).frame γ) =
      spectrum ℂ (frameHolonomy Ψ.frame γ) := by
  rw [frameHolonomy_gaugeTransform Ψ g hg hU hΨ hg_cd hγ hγU hclosed]
  exact spectrum_unitary_conj (g (γ 0)) _ (hg _ (hγU 0))

end FrameTransport

/-! ## Piecewise `C¹` Curves, Transport, and Holonomy -/

section PiecewiseC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A piecewise `C¹` curve in `U ⊆ E`, represented by a nonempty finite sequence of `C¹` segments
`γᵢ : ℝ → E` lying in `U` with matching consecutive endpoints `γᵢ(1) = γᵢ₊₁(0)`. -/
structure PiecewiseC1Curve (U : Set E) where
  /-- The ordered list of `C¹` segments. -/
  segments : List (ℝ → E)
  /-- At least one segment is present. -/
  nonempty : segments ≠ []
  /-- Each segment is `C¹`. -/
  contDiff_seg : ∀ γ ∈ segments, ContDiff ℝ 1 γ
  /-- Each segment remains inside `U`. -/
  mem_seg : ∀ γ ∈ segments, ∀ t : ℝ, γ t ∈ U
  /-- Consecutive segments match endpoints: `γᵢ(1) = γᵢ₊₁(0)`. -/
  chain : segments.IsChain (fun γ₁ γ₂ ↦ γ₁ 1 = γ₂ 0)

namespace PiecewiseC1Curve

/-- The initial point of a piecewise `C¹` curve. -/
def startPt {U : Set E} (c : PiecewiseC1Curve U) : E :=
  (c.segments.head c.nonempty) 0

/-- The terminal point of a piecewise `C¹` curve. -/
def endPt {U : Set E} (c : PiecewiseC1Curve U) : E :=
  (c.segments.getLast c.nonempty) 1

/-- The initial point of a piecewise `C¹` curve lies in `U`. -/
theorem startPt_mem {U : Set E} (c : PiecewiseC1Curve U) : c.startPt ∈ U :=
  c.mem_seg _ (List.head_mem c.nonempty) 0

/-- The terminal point of a piecewise `C¹` curve lies in `U`. -/
theorem endPt_mem {U : Set E} (c : PiecewiseC1Curve U) : c.endPt ∈ U :=
  c.mem_seg _ (List.getLast_mem c.nonempty) 1

/-- Embed a single `C¹` curve `γ` in `U` as a one-segment piecewise `C¹` curve. -/
def ofC1 {U : Set E} (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    PiecewiseC1Curve U where
  segments := [γ]
  nonempty := List.cons_ne_nil γ []
  contDiff_seg := fun η hη ↦ by simp only [List.mem_singleton] at hη; rwa [hη]
  mem_seg := fun η hη t ↦ by simp only [List.mem_singleton] at hη; rw [hη]; exact hγU t
  chain := List.isChain_singleton γ

@[simp]
theorem ofC1_startPt {U : Set E} (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    (ofC1 γ hγ hγU).startPt = γ 0 := by rfl

@[simp]
theorem ofC1_endPt {U : Set E} (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    (ofC1 γ hγ hγU).endPt = γ 1 := by rfl

end PiecewiseC1Curve

/-- Intrinsic Kato parallel transport along a piecewise `C¹` curve, obtained by composing the
propagators of its segments in order. -/
noncomputable def piecewiseKatoTransport (P : E → H →L[ℂ] H) {U : Set E}
    (c : PiecewiseC1Curve U) : H →L[ℂ] H :=
  c.segments.foldl (fun acc γ ↦ katoTransport P γ 1 ∘L acc) 1

theorem piecewiseKatoTransport_def (P : E → H →L[ℂ] H) {U : Set E} (c : PiecewiseC1Curve U) :
    piecewiseKatoTransport P c =
      c.segments.foldl (fun acc γ ↦ katoTransport P γ 1 ∘L acc) 1 := by
  rfl

@[simp]
theorem piecewiseKatoTransport_ofC1 (P : E → H →L[ℂ] H) {U : Set E} (γ : ℝ → E)
    (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    piecewiseKatoTransport P (PiecewiseC1Curve.ofC1 γ hγ hγU) = katoTransport P γ 1 := by
  simp [piecewiseKatoTransport_def, PiecewiseC1Curve.ofC1,
    show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl]

variable [CompleteSpace H]

/-- Frame parallel transport along a piecewise `C¹` curve, obtained by composing the segment
path-ordered exponentials in order. -/
noncomputable def piecewiseFrameTransport {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) {U : Set E}
    (c : PiecewiseC1Curve U) : FiberSpace m →L[ℂ] FiberSpace m :=
  c.segments.foldl (fun acc γ ↦ frameHolonomy Ψ γ ∘L acc) 1

theorem piecewiseFrameTransport_def {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) {U : Set E}
    (c : PiecewiseC1Curve U) :
    piecewiseFrameTransport Ψ c =
      c.segments.foldl (fun acc γ ↦ frameHolonomy Ψ γ ∘L acc) 1 := by
  rfl

@[simp]
theorem piecewiseFrameTransport_ofC1 {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) {U : Set E}
    (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t, γ t ∈ U) :
    piecewiseFrameTransport Ψ (PiecewiseC1Curve.ofC1 γ hγ hγU) = frameHolonomy Ψ γ := by
  simp [piecewiseFrameTransport_def, PiecewiseC1Curve.ofC1,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl]

private lemma foldl_unitary {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {α : Type*} (f : α → F →L[ℂ] F) (l : List α)
    (hf : ∀ a ∈ l, (f a).adjoint ∘L f a = 1 ∧ f a ∘L (f a).adjoint = 1)
    (acc : F →L[ℂ] F) (hacc : acc.adjoint ∘L acc = 1 ∧ acc ∘L acc.adjoint = 1) :
    (l.foldl (fun T a ↦ f a ∘L T) acc).adjoint ∘L l.foldl (fun T a ↦ f a ∘L T) acc = 1 ∧
      l.foldl (fun T a ↦ f a ∘L T) acc ∘L (l.foldl (fun T a ↦ f a ∘L T) acc).adjoint = 1 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    simp only [List.foldl_cons]
    have ha := hf a List.mem_cons_self
    refine ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb)) (f a ∘L acc) ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (f a).adjoint (f a), ha.1,
        show (1 : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F from rfl,
        ContinuousLinearMap.id_comp]
      exact hacc.1
    · rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc acc acc.adjoint, hacc.2,
        show (1 : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F from rfl,
        ContinuousLinearMap.id_comp]
      exact ha.2

/-- Unitarity of piecewise `C¹` Kato parallel transport. -/
theorem piecewiseKatoTransport_unitary {P : E → H →L[ℂ] H} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y))
    (c : PiecewiseC1Curve U) :
    (piecewiseKatoTransport P c).adjoint ∘L piecewiseKatoTransport P c = 1 ∧
      piecewiseKatoTransport P c ∘L (piecewiseKatoTransport P c).adjoint = 1 := by
  refine foldl_unitary (fun γ ↦ katoTransport P γ 1) c.segments (fun γ hγ ↦
    katoTransport_unitary hU hP hP_sa (c.contDiff_seg γ hγ) (c.mem_seg γ hγ) 1) 1
    ⟨by simp [show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          ContinuousLinearMap.adjoint_id],
     by simp [show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          ContinuousLinearMap.adjoint_id]⟩

/-- Unitarity of piecewise `C¹` frame parallel transport. -/
theorem piecewiseFrameTransport_unitary {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U)
    (c : PiecewiseC1Curve U) :
    (piecewiseFrameTransport Ψ.frame c).adjoint ∘L piecewiseFrameTransport Ψ.frame c = 1 ∧
      piecewiseFrameTransport Ψ.frame c ∘L (piecewiseFrameTransport Ψ.frame c).adjoint = 1 := by
  refine foldl_unitary (fun γ ↦ frameHolonomy Ψ.frame γ) c.segments (fun γ hγ ↦
    frameTransport_unitary Ψ hU hΨ (c.contDiff_seg γ hγ) (c.mem_seg γ hγ) 1) 1
    ⟨by simp [show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
          ContinuousLinearMap.adjoint_id],
     by simp [show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
          ContinuousLinearMap.adjoint_id]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace H] in
private lemma foldl_intertwine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : E → F →L[ℂ] H} {W : (ℝ → E) → H →L[ℂ] H} {V : (ℝ → E) → F →L[ℂ] F}
    (l : List (ℝ → E)) (hne : l ≠ [])
    (hstep : ∀ γ ∈ l, W γ ∘L L (γ 0) = L (γ 1) ∘L V γ)
    (hchain : l.IsChain (fun γ₁ γ₂ ↦ γ₁ 1 = γ₂ 0))
    (accW : H →L[ℂ] H) (accV : F →L[ℂ] F) (x₀ : E)
    (hacc : accW ∘L L x₀ = L ((l.head hne) 0) ∘L accV) :
    l.foldl (fun T γ ↦ W γ ∘L T) accW ∘L L x₀ =
      L ((l.getLast hne) 1) ∘L l.foldl (fun T γ ↦ V γ ∘L T) accV := by
  induction l generalizing accW accV x₀ with
  | nil => exact absurd rfl hne
  | cons γ₁ l ih =>
    have h1 := hstep γ₁ List.mem_cons_self
    have hcomb : (W γ₁ ∘L accW) ∘L L x₀ = L (γ₁ 1) ∘L (V γ₁ ∘L accV) := by
      calc (W γ₁ ∘L accW) ∘L L x₀
          = W γ₁ ∘L (accW ∘L L x₀) := ContinuousLinearMap.comp_assoc _ _ _
        _ = (W γ₁ ∘L L (γ₁ 0)) ∘L accV := by
            rw [show accW ∘L L x₀ = L (γ₁ 0) ∘L accV from hacc]
            exact (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = L (γ₁ 1) ∘L (V γ₁ ∘L accV) := by rw [h1, ContinuousLinearMap.comp_assoc]
    cases l with
    | nil => simpa only [List.foldl_cons, List.foldl_nil, List.getLast_singleton] using hcomb
    | cons γ₂ rest =>
      simp only [List.foldl_cons, List.getLast_cons (List.cons_ne_nil γ₂ rest)]
      rw [List.isChain_cons_cons] at hchain
      refine ih (List.cons_ne_nil γ₂ rest) (fun γ hγ ↦ hstep γ (List.mem_cons_of_mem γ₁ hγ))
        hchain.2 (W γ₁ ∘L accW) (V γ₁ ∘L accV) x₀ ?_
      simpa [hchain.1] using hcomb

/-- Intertwining property of piecewise `C¹` Kato transport:
`W_c P(c.startPt) = P(c.endPt) W_c`. -/
theorem piecewiseKatoTransport_intertwine {P : E → H →L[ℂ] H} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (c : PiecewiseC1Curve U) :
    piecewiseKatoTransport P c ∘L P c.startPt = P c.endPt ∘L piecewiseKatoTransport P c :=
  foldl_intertwine (L := P) (W := fun γ ↦ katoTransport P γ 1) (V := fun γ ↦ katoTransport P γ 1)
    c.segments c.nonempty
    (fun γ hγ ↦ katoTransport_intertwine hU hP hP_idem (c.contDiff_seg γ hγ) (c.mem_seg γ hγ) 1)
    c.chain 1 1 c.startPt
    (by simp [PiecewiseC1Curve.startPt, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl])

/-- Compatibility of piecewise `C¹` Kato transport and frame transport:
`W_c Ψ(c.startPt) = Ψ(c.endPt) U_c`. -/
theorem piecewiseKatoTransport_comp_frame {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U)
    (c : PiecewiseC1Curve U) :
    piecewiseKatoTransport P c ∘L Ψ.frame c.startPt =
      Ψ.frame c.endPt ∘L piecewiseFrameTransport Ψ.frame c :=
  foldl_intertwine (L := Ψ.frame) (W := fun γ ↦ katoTransport P γ 1)
    (V := fun γ ↦ frameHolonomy Ψ.frame γ) c.segments c.nonempty
    (fun γ hγ ↦ katoTransport_comp_frame Ψ hU hΨ (c.contDiff_seg γ hγ) (c.mem_seg γ hγ) 1)
    c.chain 1 1 c.startPt
    (by simp [PiecewiseC1Curve.startPt,
          show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
          show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl])

/-- Gauge transformation law for piecewise `C¹` frame transport:
`U'_c = g(c.endPt)* U_c g(c.startPt)`. -/
theorem piecewiseFrameTransport_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    (c : PiecewiseC1Curve U) :
    piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c =
      (g c.endPt).adjoint ∘L piecewiseFrameTransport Ψ.frame c ∘L g c.startPt := by
  have hΨ'_cd : ContDiffOn ℝ 1 (Ψ.gaugeTransform g hg).frame U := by
    have hfun : (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y :=
      funext (Ψ.gaugeTransform_frame g hg)
    rw [hfun]; exact contDiffOn_comp_clm hΨ hg_cd
  have h1 := piecewiseKatoTransport_comp_frame Ψ hU hΨ c
  have h2 := piecewiseKatoTransport_comp_frame (Ψ.gaugeTransform g hg) hU hΨ'_cd c
  simp only [LocalOrthonormalFrame.gaugeTransform_frame] at h2
  refine eq_adjoint_conj_of_frame_comp (Ψ.adjoint_comp_self _ c.endPt_mem) (hg _ c.endPt_mem).1 ?_
  calc Ψ.frame c.endPt ∘L g c.endPt ∘L
        piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c
      = (Ψ.frame c.endPt ∘L g c.endPt) ∘L
          piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c := by
          simp [ContinuousLinearMap.comp_assoc]
    _ = (piecewiseKatoTransport P c ∘L Ψ.frame c.startPt) ∘L g c.startPt := by
          rw [← h2]; simp [ContinuousLinearMap.comp_assoc]
    _ = Ψ.frame c.endPt ∘L piecewiseFrameTransport Ψ.frame c ∘L g c.startPt := by
          rw [h1]; simp [ContinuousLinearMap.comp_assoc]

/-- Gauge conjugation for closed piecewise `C¹` loops (`c.startPt = c.endPt`). -/
theorem piecewiseFrameTransport_gaugeTransform_closed {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    (c : PiecewiseC1Curve U) (hclosed : c.startPt = c.endPt) :
    piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c =
      (g c.startPt).adjoint ∘L piecewiseFrameTransport Ψ.frame c ∘L g c.startPt := by
  rw [piecewiseFrameTransport_gaugeTransform Ψ g hg hU hΨ hg_cd c, ← hclosed]

/-- Gauge invariance of `tr(U_c)` for a closed piecewise `C¹` loop. -/
theorem trace_piecewiseFrameTransport_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    (c : PiecewiseC1Curve U) (hclosed : c.startPt = c.endPt) :
    LinearMap.trace ℂ (FiberSpace m)
        (piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c).toLinearMap =
      LinearMap.trace ℂ (FiberSpace m) (piecewiseFrameTransport Ψ.frame c).toLinearMap := by
  rw [piecewiseFrameTransport_gaugeTransform_closed Ψ g hg hU hΨ hg_cd c hclosed]
  exact trace_unitary_conj (g c.startPt) _ (hg _ c.startPt_mem).2

/-- Gauge invariance of `det(U_c)` for a closed piecewise `C¹` loop. -/
theorem det_piecewiseFrameTransport_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    (c : PiecewiseC1Curve U) (hclosed : c.startPt = c.endPt) :
    LinearMap.det (piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c).toLinearMap =
      LinearMap.det (piecewiseFrameTransport Ψ.frame c).toLinearMap := by
  rw [piecewiseFrameTransport_gaugeTransform_closed Ψ g hg hU hΨ hg_cd c hclosed]
  exact det_unitary_conj (g c.startPt) _ (hg _ c.startPt_mem).1

/-- Gauge invariance of `Spec(U_c)` for a closed piecewise `C¹` loop. -/
theorem spectrum_piecewiseFrameTransport_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ.frame U) (hg_cd : ContDiffOn ℝ 1 g U)
    (c : PiecewiseC1Curve U) (hclosed : c.startPt = c.endPt) :
    spectrum ℂ (piecewiseFrameTransport (Ψ.gaugeTransform g hg).frame c) =
      spectrum ℂ (piecewiseFrameTransport Ψ.frame c) := by
  rw [piecewiseFrameTransport_gaugeTransform_closed Ψ g hg hU hΨ hg_cd c hclosed]
  exact spectrum_unitary_conj (g c.startPt) _ (hg _ c.startPt_mem)

end PiecewiseC1

end

end Papers.arxiv_2605_28326
