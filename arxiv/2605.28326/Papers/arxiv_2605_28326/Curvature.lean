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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Berry Curvature, Projection Formula, and Gauge Covariance

Formalizes the complex `u(m)`/`U(m)` and real `o(m)`/`O(m)` Berry curvatures `F = dA + A ∧ A`,
the 2D local-coordinate and component formulas, skew-adjointness, the projection curvature identity
`F = P₀ [dP₀, dP₀] P₀` (Proposition 6) and its intrinsic realization `F_∇ = ∇²`, unitary,
orthogonal, and general `GL(m, ℂ)` gauge covariance `F' = g⁻¹ F g`, and gauge invariance of its
trace, determinant, and spectrum from arXiv:2605.28326v1 (§3.4 and Appendix A).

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

private lemma contDiffAt_adjoint_clm {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {r : WithTop ℕ∞} {f : E → F →L[ℂ] G} {x : E} (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y ↦ (f y).adjoint) x :=
  (adjointCLM (F := F) (G := G)).contDiff.contDiffAt.comp x hf

private lemma contDiffAt_comp_clm {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {r : WithTop ℕ∞} {f : E → G →L[ℂ] K} {g : E → F →L[ℂ] G} {x : E}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ContDiffAt ℝ r (fun y ↦ f y ∘L g y) x :=
  ((compBilinCLM (F := F) (G := G) (K := K)).isBoundedBilinearMap.contDiff.contDiffAt).comp x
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

private lemma fderiv_clm_apply_vec {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → F →L[ℂ] G} {s : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) (v : E) :
    fderiv ℝ (fun y ↦ f y (s y)) x v = f x (fderiv ℝ s x v) + fderiv ℝ f x v (s x) := by
  let R : (F →L[ℂ] G) →L[ℝ] (F →L[ℝ] G) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F G ℝ ℝ).toContinuousLinearMap
  have hfd := (R.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hs.hasFDerivAt
  simpa [R] using congrArg (fun T : E →L[ℝ] G ↦ T v) hfd.fderiv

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


end Helpers

/-! ## Berry Curvature `F = dA + A ∧ A` -/

section BerryCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Berry curvature `2`-form `F(v, w) = dA(v, w) + [A(v), A(w)]` associated with a local
frame `Ψ : E → ℂ^m →L[ℂ] H`. -/
noncomputable def berryCurvature {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x v w : E) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  fderiv ℝ (berryConnectionCLM Ψ) x v w - fderiv ℝ (berryConnectionCLM Ψ) x w v +
    (berryConnection Ψ x v ∘L berryConnection Ψ x w -
      berryConnection Ψ x w ∘L berryConnection Ψ x v)

theorem berryCurvature_def {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x v w : E) :
    berryCurvature Ψ x v w =
      fderiv ℝ (berryConnectionCLM Ψ) x v w - fderiv ℝ (berryConnectionCLM Ψ) x w v +
        (berryConnection Ψ x v ∘L berryConnection Ψ x w -
          berryConnection Ψ x w ∘L berryConnection Ψ x v) := by
  rfl

/-- Antisymmetry of the Berry curvature: `F(v, w) = -F(w, v)`. -/
theorem berryCurvature_antisymm {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x v w : E) :
    berryCurvature Ψ x v w = -berryCurvature Ψ x w v := by
  simp only [berryCurvature_def]
  abel

private lemma differentiableAt_berryConnectionCLM {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {x : E}
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    DifferentiableAt ℝ (berryConnectionCLM Ψ) x := by
  let compE := ContinuousLinearMap.compL ℝ E (FiberSpace m →L[ℂ] H)
    (FiberSpace m →L[ℂ] FiberSpace m)
  let leftMul : (H →L[ℂ] FiberSpace m) →L[ℝ]
      ((FiberSpace m →L[ℂ] H) →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) :=
    compBilinCLM (F := FiberSpace m) (G := H) (K := FiberSpace m)
  have heq : berryConnectionCLM Ψ = fun y ↦ compE (leftMul (Ψ y).adjoint) (fderiv ℝ Ψ y) := by
    funext y
    ext v ξ
    rw [berryConnectionCLM_apply, berryConnection_def]
    rfl
  rw [heq]
  have h1 : DifferentiableAt ℝ (fun y ↦ leftMul (Ψ y).adjoint) x :=
    leftMul.differentiableAt.comp x ((contDiffAt_adjoint_clm hΨ).differentiableAt (by decide))
  have h2 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  exact (compE.isBoundedBilinearMap.hasFDerivAt
    (leftMul (Ψ x).adjoint, fderiv ℝ Ψ x)).differentiableAt.comp x (h1.prodMk h2)

private lemma fderiv_berryConnectionCLM_apply {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {x : E}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (v w : E) :
    fderiv ℝ (berryConnectionCLM Ψ) x v w =
      (fderiv ℝ Ψ x v).adjoint ∘L fderiv ℝ Ψ x w +
        (Ψ x).adjoint ∘L fderiv ℝ (fderiv ℝ Ψ) x v w := by
  have hdiffA := differentiableAt_berryConnectionCLM hΨ
  let evW : (E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) →L[ℝ]
      (FiberSpace m →L[ℂ] FiberSpace m) :=
    ContinuousLinearMap.apply ℝ (FiberSpace m →L[ℂ] FiberSpace m) w
  have hev_fun : (fun y ↦ berryConnection Ψ y w) = evW ∘ berryConnectionCLM Ψ :=
    funext fun y ↦ (berryConnectionCLM_apply Ψ y w).symm
  have hev : HasFDerivAt (fun y ↦ berryConnection Ψ y w)
      (evW.comp (fderiv ℝ (berryConnectionCLM Ψ) x)) x := by
    rw [hev_fun]
    exact evW.hasFDerivAt.comp x hdiffA.hasFDerivAt
  have hlhs : fderiv ℝ (berryConnectionCLM Ψ) x v w =
      fderiv ℝ (fun y ↦ berryConnection Ψ y w) x v := by
    simpa [evW] using (congrArg (fun T : E →L[ℝ] _ ↦ T v) hev.fderiv).symm
  rw [hlhs]
  have hfun : (fun y ↦ berryConnection Ψ y w) = fun y ↦ (Ψ y).adjoint ∘L fderiv ℝ Ψ y w :=
    funext fun y ↦ berryConnection_def Ψ y w
  rw [hfun]
  have hΨ_diff : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by decide)
  have hAdj_diff : DifferentiableAt ℝ (fun y ↦ (Ψ y).adjoint) x :=
    (contDiffAt_adjoint_clm hΨ).differentiableAt (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  let evW' : (E →L[ℝ] (FiberSpace m →L[ℂ] H)) →L[ℝ] (FiberSpace m →L[ℂ] H) :=
    ContinuousLinearMap.apply ℝ (FiberSpace m →L[ℂ] H) w
  have hdW : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y w) (evW'.comp (fderiv ℝ (fderiv ℝ Ψ) x)) x :=
    evW'.hasFDerivAt.comp x hfderiv_diff.hasFDerivAt
  rw [fderiv_comp_clm_apply hAdj_diff hdW.differentiableAt v, fderiv_adjoint_apply hΨ_diff v,
    hdW.fderiv]
  rfl

/-- Two-dimensional coordinate formula `F_{dt} = ∂_d A_t - ∂_t A_d + [A_d, A_t]` on `ℝ × ℝ`. -/
theorem berryCurvature_coord_2d {m : ℕ} {Ψ : ℝ × ℝ → FiberSpace m →L[ℂ] H} {d t : ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ (d, t)) :
    berryCurvature Ψ (d, t) (1, 0) (0, 1) =
      deriv (fun d' ↦ berryConnection Ψ (d', t) (0, 1)) d -
        deriv (fun t' ↦ berryConnection Ψ (d, t') (1, 0)) t +
        (berryConnection Ψ (d, t) (1, 0) ∘L berryConnection Ψ (d, t) (0, 1) -
          berryConnection Ψ (d, t) (0, 1) ∘L berryConnection Ψ (d, t) (1, 0)) := by
  have hdiffA := differentiableAt_berryConnectionCLM hΨ
  let ev1 : (ℝ × ℝ →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) →L[ℝ]
      (FiberSpace m →L[ℂ] FiberSpace m) := ContinuousLinearMap.apply ℝ _ (0, 1)
  let ev2 : (ℝ × ℝ →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) →L[ℝ]
      (FiberSpace m →L[ℂ] FiberSpace m) := ContinuousLinearMap.apply ℝ _ (1, 0)
  have h1 : HasDerivAt (fun d' ↦ berryConnection Ψ (d', t) (0, 1))
      (fderiv ℝ (berryConnectionCLM Ψ) (d, t) (1, 0) (0, 1)) d := by
    have hline : HasDerivAt (fun d' : ℝ ↦ (d', t)) ((1 : ℝ), (0 : ℝ)) d := by
      have h := (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt (x := d)).add_const (0, t)).hasDerivAt
      simpa using h
    have hcomp := (ev1.hasFDerivAt.comp (d, t) hdiffA.hasFDerivAt).comp_hasDerivAt d hline
    simpa [ev1, Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun t' ↦ berryConnection Ψ (d, t') (1, 0))
      (fderiv ℝ (berryConnectionCLM Ψ) (d, t) (0, 1) (1, 0)) t := by
    have hline : HasDerivAt (fun t' : ℝ ↦ (d, t')) ((0 : ℝ), (1 : ℝ)) t := by
      have h :=
        (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt (x := t)).add_const (d, 0)).hasDerivAt
      simpa using h
    have hcomp := (ev2.hasFDerivAt.comp (d, t) hdiffA.hasFDerivAt).comp_hasDerivAt t hline
    simpa [ev2, Function.comp_def] using hcomp
  rw [berryCurvature_def, h1.deriv, h2.deriv]

/-- Component formula
`F_{ab}(v, w) = dA_{ab}(v, w) + ∑_c (A_{ac}(v) A_{cb}(w) - A_{ac}(w) A_{cb}(v))` in the standard
basis of `ℂ^m`. -/
theorem berryCurvature_entry {m : ℕ} {Ψ : E → FiberSpace m →L[ℂ] H} {x : E}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (v w : E) (a b : Fin m) :
    berryCurvature Ψ x v w (EuclideanSpace.single b 1) a =
      fderiv ℝ (fun y ↦ berryConnection Ψ y w (EuclideanSpace.single b 1) a) x v -
        fderiv ℝ (fun y ↦ berryConnection Ψ y v (EuclideanSpace.single b 1) a) x w +
        ∑ c : Fin m,
          (berryConnection Ψ x v (EuclideanSpace.single c 1) a *
              berryConnection Ψ x w (EuclideanSpace.single b 1) c -
            berryConnection Ψ x w (EuclideanSpace.single c 1) a *
              berryConnection Ψ x v (EuclideanSpace.single b 1) c) := by
  have hdiffA := differentiableAt_berryConnectionCLM hΨ
  have hentry : ∀ u₁ u₂ : E,
      fderiv ℝ (berryConnectionCLM Ψ) x u₁ u₂ (EuclideanSpace.single b 1) a =
        fderiv ℝ (fun y ↦ berryConnection Ψ y u₂ (EuclideanSpace.single b 1) a) x u₁ := by
    intro u₁ u₂
    let ev1 : (E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) →L[ℝ]
        (FiberSpace m →L[ℂ] FiberSpace m) := ContinuousLinearMap.apply ℝ _ u₂
    let ev2 : (FiberSpace m →L[ℂ] FiberSpace m) →L[ℝ] FiberSpace m :=
      (ContinuousLinearMap.apply ℂ (FiberSpace m) (EuclideanSpace.single b 1)).restrictScalars ℝ
    let ev3 : FiberSpace m →L[ℝ] ℂ :=
      (EuclideanSpace.proj a : FiberSpace m →L[ℂ] ℂ).restrictScalars ℝ
    have hcomp := ((ev3.comp ev2).comp ev1).hasFDerivAt.comp x hdiffA.hasFDerivAt
    simpa [ev1, ev2, ev3, Function.comp_def] using (congrArg (fun T : E →L[ℝ] ℂ ↦ T u₁)
      hcomp.fderiv).symm
  have hcomp_entry : ∀ S T : FiberSpace m →L[ℂ] FiberSpace m,
      (S ∘L T) (EuclideanSpace.single b 1) a =
        ∑ c : Fin m, S (EuclideanSpace.single c 1) a * T (EuclideanSpace.single b 1) c := by
    intro S T
    have hdecomp : T (EuclideanSpace.single b 1) =
        ∑ c : Fin m, T (EuclideanSpace.single b 1) c • EuclideanSpace.single c (1 : ℂ) := by
      ext i
      simp [Pi.single_apply]
    have hproj : (S ∘L T) (EuclideanSpace.single b 1) a =
        (EuclideanSpace.proj a : FiberSpace m →L[ℂ] ℂ) (S (T (EuclideanSpace.single b 1))) := rfl
    conv_lhs => rw [hproj, hdecomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (EuclideanSpace.proj a : FiberSpace m →L[ℂ] ℂ)
        (S (T (EuclideanSpace.single b 1) c • EuclideanSpace.single c (1 : ℂ))) = _
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [berryCurvature_def]
  simp only [add_apply, sub_apply, PiLp.add_apply, PiLp.sub_apply, hentry v w, hentry w v,
    hcomp_entry, Finset.sum_sub_distrib]

/-! ## Proposition 6: Projection Curvature Formula & Intrinsic Connection Curvature -/

/-- Skew-adjointness of the intrinsic projection curvature `F(v, w)* = -F(v, w)` for a `C¹`
self-adjoint projection family. -/
theorem projectionCurvature_adjoint_eq_neg {P : E → H →L[ℂ] H} {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (hP_diff : DifferentiableAt ℝ P x)
    (hP_sa : ∀ y ∈ U, IsSelfAdjoint (P y)) (v w : E) :
    (projectionCurvature P x v w).adjoint = -projectionCurvature P x v w := by
  have hPx : (P x).adjoint = P x := by
    have := hP_sa x hx
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
  have hdv := fderiv_proj_self_adjoint hU hx hP_diff hP_sa v
  have hdw := fderiv_proj_self_adjoint hU hx hP_diff hP_sa w
  rw [projectionCurvature_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hPx, hdv, hdw,
    ← neg_sub (fderiv ℝ P x v ∘L fderiv ℝ P x w), ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]

/-- Proposition 6 (frame side): for a `C²` local orthonormal frame `Ψ` of `P` on open `U`,
`F = Ψ* (P [dP, dP] P) Ψ`. -/
theorem berryCurvature_eq_frame_projectionCurvature {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (v w : E) :
    berryCurvature Ψ.frame x v w =
      (Ψ.frame x).adjoint ∘L projectionCurvature P x v w ∘L Ψ.frame x := by
  have hΨ_diff : DifferentiableAt ℝ Ψ.frame x := hΨ.differentiableAt (by decide)
  have hAdj_diff : DifferentiableAt ℝ (fun y ↦ (Ψ.frame y).adjoint) x :=
    (contDiffAt_adjoint_clm hΨ).differentiableAt (by decide)
  have hsymm : fderiv ℝ (fderiv ℝ Ψ.frame) x v w = fderiv ℝ (fderiv ℝ Ψ.frame) x w v :=
    hΨ.isSymmSndFDerivAt (by simp) v w
  have hdA : fderiv ℝ (berryConnectionCLM Ψ.frame) x v w -
      fderiv ℝ (berryConnectionCLM Ψ.frame) x w v =
      (fderiv ℝ Ψ.frame x v).adjoint ∘L fderiv ℝ Ψ.frame x w -
        (fderiv ℝ Ψ.frame x w).adjoint ∘L fderiv ℝ Ψ.frame x v := by
    rw [fderiv_berryConnectionCLM_apply hΨ v w, fderiv_berryConnectionCLM_apply hΨ w v, hsymm]
    abel
  have hAA : ∀ u₁ u₂ : E,
      berryConnection Ψ.frame x u₁ ∘L berryConnection Ψ.frame x u₂ =
        -((fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂) := by
    intro u₁ u₂
    have hskew := berryConnection_adjoint_eq_neg Ψ hU hx hΨ_diff u₁
    have hA1 : berryConnection Ψ.frame x u₁ = -((fderiv ℝ Ψ.frame x u₁).adjoint ∘L Ψ.frame x) := by
      have h1 : (berryConnection Ψ.frame x u₁).adjoint =
          (fderiv ℝ Ψ.frame x u₁).adjoint ∘L Ψ.frame x := by
        rw [berryConnection_def, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      rw [← neg_neg (berryConnection Ψ.frame x u₁), ← hskew, h1]
    rw [hA1, berryConnection_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (Ψ.frame x) (Ψ.frame x).adjoint, Ψ.self_comp_adjoint x hx]
  have hP_ev : (fun y ↦ Ψ.frame y ∘L (Ψ.frame y).adjoint) =ᶠ[𝓝 x] P :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ Ψ.self_comp_adjoint y hy
  have hdP : ∀ u : E, fderiv ℝ P x u =
      fderiv ℝ Ψ.frame x u ∘L (Ψ.frame x).adjoint +
        Ψ.frame x ∘L (fderiv ℝ Ψ.frame x u).adjoint := fun u ↦ by
    rw [← hP_ev.fderiv_eq, fderiv_comp_clm_apply hΨ_diff hAdj_diff u,
      fderiv_adjoint_apply hΨ_diff u]
  have hterm : ∀ u₁ u₂ : E,
      (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ ∘L fderiv ℝ P x u₂ ∘L Ψ.frame x =
        (fderiv ℝ Ψ.frame x u₁).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
          (fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂ := by
    intro u₁ u₂
    have hleft : (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ =
        berryConnection Ψ.frame x u₁ ∘L (Ψ.frame x).adjoint + (fderiv ℝ Ψ.frame x u₁).adjoint := by
      rw [hdP u₁, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
        show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
        ContinuousLinearMap.id_comp, berryConnection_def]
    have hright : fderiv ℝ P x u₂ ∘L Ψ.frame x =
        fderiv ℝ Ψ.frame x u₂ - Ψ.frame x ∘L berryConnection Ψ.frame x u₂ := by
      have hskew := berryConnection_adjoint_eq_neg Ψ hU hx hΨ_diff u₂
      have h1 : (fderiv ℝ Ψ.frame x u₂).adjoint ∘L Ψ.frame x = -berryConnection Ψ.frame x u₂ := by
        rw [← hskew, berryConnection_def, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      rw [hdP u₂, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
        show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
        ContinuousLinearMap.comp_id, h1, ContinuousLinearMap.comp_neg, ← sub_eq_add_neg]
    calc (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ ∘L fderiv ℝ P x u₂ ∘L Ψ.frame x
        = ((Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁) ∘L (fderiv ℝ P x u₂ ∘L Ψ.frame x) := by
            simp [ContinuousLinearMap.comp_assoc]
      _ = (berryConnection Ψ.frame x u₁ ∘L (Ψ.frame x).adjoint +
              (fderiv ℝ Ψ.frame x u₁).adjoint) ∘L
            (fderiv ℝ Ψ.frame x u₂ - Ψ.frame x ∘L berryConnection Ψ.frame x u₂) := by
            rw [hleft, hright]
      _ = (berryConnection Ψ.frame x u₁ ∘L (Ψ.frame x).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
            berryConnection Ψ.frame x u₁ ∘L ((Ψ.frame x).adjoint ∘L Ψ.frame x) ∘L
              berryConnection Ψ.frame x u₂) +
          ((fderiv ℝ Ψ.frame x u₁).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
            (fderiv ℝ Ψ.frame x u₁).adjoint ∘L (Ψ.frame x ∘L (Ψ.frame x).adjoint) ∘L
              fderiv ℝ Ψ.frame x u₂) := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.comp_assoc, berryConnection_def]
            abel
      _ = (fderiv ℝ Ψ.frame x u₁).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
            (fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂ := by
            rw [Ψ.adjoint_comp_self x hx, Ψ.self_comp_adjoint x hx,
              show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
              ContinuousLinearMap.id_comp, ← berryConnection_def, sub_self, zero_add]
  have hPΨ := Ψ.proj_comp_frame hx
  have hΨP : (Ψ.frame x).adjoint ∘L P x = (Ψ.frame x).adjoint := by
    rw [← Ψ.self_comp_adjoint x hx, ← ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
      show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
      ContinuousLinearMap.id_comp]
  have hrhs : (Ψ.frame x).adjoint ∘L projectionCurvature P x v w ∘L Ψ.frame x =
      (Ψ.frame x).adjoint ∘L fderiv ℝ P x v ∘L fderiv ℝ P x w ∘L Ψ.frame x -
        (Ψ.frame x).adjoint ∘L fderiv ℝ P x w ∘L fderiv ℝ P x v ∘L Ψ.frame x := by
    rw [projectionCurvature_def]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, hPΨ]
    simp only [← ContinuousLinearMap.comp_assoc (Ψ.frame x).adjoint (P x), hΨP]
  rw [berryCurvature_def, hdA, hAA v w, hAA w v, hrhs, hterm v w, hterm w v]
  abel

/-- Proposition 6 (projection side): for a `C²` local orthonormal frame `Ψ` of `P` on open `U`,
`Ψ F Ψ* = P [dP, dP] P`. -/
theorem frame_berryCurvature_frameAdjoint_eq_projectionCurvature {P : E → H →L[ℂ] H} {U : Set E}
    {m : ℕ} (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (v w : E) :
    Ψ.frame x ∘L berryCurvature Ψ.frame x v w ∘L (Ψ.frame x).adjoint =
      projectionCurvature P x v w := by
  rw [berryCurvature_eq_frame_projectionCurvature Ψ hU hx hΨ v w]
  have hP2 : P x ∘L P x = P x := Ψ.isIdempotent_proj hx
  rw [projectionCurvature_def]
  simp only [← ContinuousLinearMap.comp_assoc, Ψ.self_comp_adjoint x hx]
  simp only [ContinuousLinearMap.comp_assoc, Ψ.self_comp_adjoint x hx, hP2]

/-- Skew-adjointness of the Berry curvature `F(v, w)* = -F(v, w)`. -/
theorem berryCurvature_adjoint_eq_neg {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (v w : E) :
    (berryCurvature Ψ.frame x v w).adjoint = -berryCurvature Ψ.frame x v w := by
  have hP_ev : (fun y ↦ Ψ.frame y ∘L (Ψ.frame y).adjoint) =ᶠ[𝓝 x] P :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ Ψ.self_comp_adjoint y hy
  have hP_diff : DifferentiableAt ℝ P x :=
    ((contDiffAt_comp_clm hΨ (contDiffAt_adjoint_clm hΨ)).differentiableAt
      (by decide)).congr_of_eventuallyEq hP_ev.symm
  rw [berryCurvature_eq_frame_projectionCurvature Ψ hU hx hΨ v w,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,
    projectionCurvature_adjoint_eq_neg hU hx hP_diff (fun y hy ↦ Ψ.isSelfAdjoint_proj hy) v w,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace H] in
/-- Intrinsic connection curvature identity `F_∇ = ∇²`: for any `C²` projection family `P` on open
`U` and any `C²` section `s` with `P s = s` on `U`,
`∇_v (∇_w s) - ∇_w (∇_v s) = P [dP(v), dP(w)] P s`. -/
theorem naturalConnection_curvature_eq_projectionCurvature {P : E → H →L[ℂ] H} {U : Set E}
    (hU : IsOpen U) {s : E → H} {x : E} (hx : x ∈ U)
    (hP : ContDiffAt ℝ 2 P x) (hP_idem : ∀ y ∈ U, P y ∘L P y = P y)
    (hs : ContDiffAt ℝ 2 s x) (hsP : ∀ y ∈ U, P y (s y) = s y) (v w : E) :
    naturalConnection P (fun y ↦ naturalConnection P s y w) x v -
        naturalConnection P (fun y ↦ naturalConnection P s y v) x w =
      projectionCurvature P x v w (s x) := by
  have hP_diff : DifferentiableAt ℝ P x := hP.differentiableAt (by decide)
  have hs_diff : DifferentiableAt ℝ s x := hs.differentiableAt (by decide)
  have hds_diff : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hstep : ∀ u₁ u₂ : E,
      naturalConnection P (fun y ↦ naturalConnection P s y u₂) x u₁ =
        P x (fderiv ℝ P x u₁ (fderiv ℝ P x u₂ (s x))) +
          P x (fderiv ℝ (fderiv ℝ s) x u₁ u₂) := by
    intro u₁ u₂
    let ev₂ : (E →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H u₂
    have hdsu₂ : HasFDerivAt (fun y ↦ fderiv ℝ s y u₂) (ev₂.comp (fderiv ℝ (fderiv ℝ s) x)) x :=
      ev₂.hasFDerivAt.comp x hds_diff.hasFDerivAt
    have h1 : fderiv ℝ (fun y ↦ naturalConnection P s y u₂) x u₁ =
        P x (fderiv ℝ (fderiv ℝ s) x u₁ u₂) + fderiv ℝ P x u₁ (fderiv ℝ s x u₂) := by
      have hfun : (fun y ↦ naturalConnection P s y u₂) = fun y ↦ P y (fderiv ℝ s y u₂) :=
        funext fun y ↦ naturalConnection_apply P s y u₂
      rw [hfun, fderiv_clm_apply_vec hP_diff hdsu₂.differentiableAt u₁, hdsu₂.fderiv]
      rfl
    have hev_s : (fun y ↦ P y (s y)) =ᶠ[𝓝 x] s := Filter.eventually_of_mem (hU.mem_nhds hx) hsP
    have hds_rel : fderiv ℝ s x u₂ = P x (fderiv ℝ s x u₂) + fderiv ℝ P x u₂ (s x) := by
      have h := congrArg (fun T : E →L[ℝ] H ↦ T u₂) hev_s.fderiv_eq
      rw [fderiv_clm_apply_vec hP_diff hs_diff u₂] at h
      exact h.symm
    have hPdPP : P x (fderiv ℝ P x u₁ (P x (fderiv ℝ s x u₂))) = 0 := by
      simpa using congrArg (fun T : H →L[ℂ] H ↦ T (fderiv ℝ s x u₂))
        (proj_comp_fderiv_proj_comp_proj hU hx hP_diff hP_idem u₁)
    have hPP : P x (P x (fderiv ℝ (fderiv ℝ s) x u₁ u₂)) =
        P x (fderiv ℝ (fderiv ℝ s) x u₁ u₂) :=
      congrArg (fun T : H →L[ℂ] H ↦ T (fderiv ℝ (fderiv ℝ s) x u₁ u₂)) (hP_idem x hx)
    rw [naturalConnection_apply, h1, map_add, hPP, hds_rel, map_add, map_add, hPdPP, zero_add,
      add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ s) x v w = fderiv ℝ (fderiv ℝ s) x w v :=
    hs.isSymmSndFDerivAt (by simp) v w
  rw [hstep v w, hstep w v, hsymm, add_sub_add_right_eq_sub, projectionCurvature_def]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub, hsP x hx]

/-! ## Gauge Covariance & Gauge Invariants of Curvature -/

/-- Gauge covariance of the Berry curvature under a `C²` unitary change of frame `Ψ' = Ψ g`:
`F' = g* F g`. -/
theorem berryCurvature_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (hg_cd : ContDiffAt ℝ 2 g x) (v w : E) :
    berryCurvature (Ψ.gaugeTransform g hg).frame x v w =
      (g x).adjoint ∘L berryCurvature Ψ.frame x v w ∘L g x := by
  have hΨ'_cd : ContDiffAt ℝ 2 (Ψ.gaugeTransform g hg).frame x := by
    have hfun : (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y :=
      funext (Ψ.gaugeTransform_frame g hg)
    rw [hfun]
    exact contDiffAt_comp_clm hΨ hg_cd
  rw [berryCurvature_eq_frame_projectionCurvature (Ψ.gaugeTransform g hg) hU hx hΨ'_cd v w,
    berryCurvature_eq_frame_projectionCurvature Ψ hU hx hΨ v w,
    LocalOrthonormalFrame.gaugeTransform_frame, ContinuousLinearMap.adjoint_comp]
  simp [ContinuousLinearMap.comp_assoc]

/-- Gauge invariance of `tr(F)` under `C²` unitary gauge transformations. -/
theorem trace_berryCurvature_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (hg_cd : ContDiffAt ℝ 2 g x) (v w : E) :
    LinearMap.trace ℂ (FiberSpace m)
        (berryCurvature (Ψ.gaugeTransform g hg).frame x v w).toLinearMap =
      LinearMap.trace ℂ (FiberSpace m) (berryCurvature Ψ.frame x v w).toLinearMap := by
  rw [berryCurvature_gaugeTransform Ψ g hg hU hx hΨ hg_cd v w]
  exact trace_unitary_conj (g x) _ (hg x hx).2

/-- Gauge invariance of `det(F)` under `C²` unitary gauge transformations. -/
theorem det_berryCurvature_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (hg_cd : ContDiffAt ℝ 2 g x) (v w : E) :
    LinearMap.det (berryCurvature (Ψ.gaugeTransform g hg).frame x v w).toLinearMap =
      LinearMap.det (berryCurvature Ψ.frame x v w).toLinearMap := by
  rw [berryCurvature_gaugeTransform Ψ g hg hU hx hΨ hg_cd v w]
  exact det_unitary_conj (g x) _ (hg x hx).1

/-- Gauge invariance of `Spec(F)` under `C²` unitary gauge transformations. -/
theorem spectrum_berryCurvature_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (hg_cd : ContDiffAt ℝ 2 g x) (v w : E) :
    spectrum ℂ (berryCurvature (Ψ.gaugeTransform g hg).frame x v w) =
      spectrum ℂ (berryCurvature Ψ.frame x v w) := by
  rw [berryCurvature_gaugeTransform Ψ g hg hU hx hΨ hg_cd v w]
  exact spectrum_unitary_conj (g x) _ (hg x hx)

end BerryCurvature

/-! ## Real-Case (`o(m)` / `O(m)`) Berry Curvature and General `GL(m, ℂ)` Gauge Covariance -/

section RealAndGLCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section RealCurvature

private noncomputable def realAdjointCLM {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] : (F →L[ℝ] G) →L[ℝ] (G →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.adjoint
      map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
      map_smul' := fun c T ↦ map_smul ContinuousLinearMap.adjoint c T }
    1 (fun T ↦ by change ‖T.adjoint‖ ≤ 1 * ‖T‖; rw [one_mul, ContinuousLinearMap.adjoint.norm_map])

private lemma contDiffAt_real_adjoint_clm {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {r : WithTop ℕ∞} {f : E → F →L[ℝ] G} {x : E} (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y ↦ (f y).adjoint) x :=
  (realAdjointCLM (F := F) (G := G)).contDiff.contDiffAt.comp x hf

private lemma fderiv_real_adjoint_apply {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f : E → F →L[ℝ] G} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).adjoint) x v = (fderiv ℝ f x v).adjoint := by
  have h := (realAdjointCLM (F := F) (G := G)).hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ ((realAdjointCLM (F := F) (G := G)) ∘ f) x v = _
  rw [h.fderiv]; rfl

private lemma contDiffAt_real_comp_clm {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {r : WithTop ℕ∞} {f : E → G →L[ℝ] K} {g : E → F →L[ℝ] G} {x : E}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ContDiffAt ℝ r (fun y ↦ f y ∘L g y) x :=
  ((ContinuousLinearMap.compL ℝ F G K).isBoundedBilinearMap.contDiff.contDiffAt).comp x
    (hf.prodMk hg)

private lemma fderiv_real_comp_clm_apply {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : E → G →L[ℝ] K} {g : E → F →L[ℝ] G} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y ∘L g y) x v = fderiv ℝ f x v ∘L g x + f x ∘L fderiv ℝ g x v := by
  rw [(hf.hasFDerivAt.clm_comp hg.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- The intrinsic real projection curvature `F(v, w) = P [dP(v), dP(w)] P`. -/
noncomputable def realProjectionCurvature {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : E → H →L[ℝ] H) (x v w : E) : H →L[ℝ] H :=
  P x ∘L (fderiv ℝ P x v ∘L fderiv ℝ P x w - fderiv ℝ P x w ∘L fderiv ℝ P x v) ∘L P x

theorem realProjectionCurvature_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : E → H →L[ℝ] H) (x v w : E) :
    realProjectionCurvature P x v w =
      P x ∘L (fderiv ℝ P x v ∘L fderiv ℝ P x w - fderiv ℝ P x w ∘L fderiv ℝ P x v) ∘L P x := by
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The real Berry curvature `2`-form `F(v, w) = dA(v, w) + [A(v), A(w)]` associated with a real
local frame `Ψ : E → ℝ^m →L[ℝ] H`. -/
noncomputable def realBerryCurvature {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v w : E) :
    RealFiberSpace m →L[ℝ] RealFiberSpace m :=
  fderiv ℝ (realBerryConnectionCLM Ψ) x v w - fderiv ℝ (realBerryConnectionCLM Ψ) x w v +
    (realBerryConnection Ψ x v ∘L realBerryConnection Ψ x w -
      realBerryConnection Ψ x w ∘L realBerryConnection Ψ x v)

theorem realBerryCurvature_def {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v w : E) :
    realBerryCurvature Ψ x v w =
      fderiv ℝ (realBerryConnectionCLM Ψ) x v w - fderiv ℝ (realBerryConnectionCLM Ψ) x w v +
        (realBerryConnection Ψ x v ∘L realBerryConnection Ψ x w -
          realBerryConnection Ψ x w ∘L realBerryConnection Ψ x v) := by
  rfl

/-- Antisymmetry of the real Berry curvature: `F(v, w) = -F(w, v)`. -/
theorem realBerryCurvature_antisymm {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v w : E) :
    realBerryCurvature Ψ x v w = -realBerryCurvature Ψ x w v := by
  simp only [realBerryCurvature_def]; abel

private lemma fderiv_realBerryConnectionCLM_apply {m : ℕ}
    {Ψ : E → RealFiberSpace m →L[ℝ] H} {x : E} (hΨ : ContDiffAt ℝ 2 Ψ x) (v w : E) :
    fderiv ℝ (realBerryConnectionCLM Ψ) x v w =
      (fderiv ℝ Ψ x v).adjoint ∘L fderiv ℝ Ψ x w +
        (Ψ x).adjoint ∘L fderiv ℝ (fderiv ℝ Ψ) x v w := by
  have hΨ_diff : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by decide)
  have hAdj_diff : DifferentiableAt ℝ (fun y ↦ (Ψ y).adjoint) x :=
    (contDiffAt_real_adjoint_clm hΨ).differentiableAt (by decide)
  have h2 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hdiffA : DifferentiableAt ℝ (realBerryConnectionCLM Ψ) x := by
    let leftMul := ContinuousLinearMap.compL ℝ (RealFiberSpace m) H (RealFiberSpace m)
    have heq : realBerryConnectionCLM Ψ = fun y ↦ leftMul (Ψ y).adjoint ∘L fderiv ℝ Ψ y := by
      funext y; ext u ξ; rw [realBerryConnectionCLM_apply, realBerryConnection_def]; rfl
    rw [heq]
    exact ((leftMul.differentiableAt.comp x hAdj_diff).hasFDerivAt.clm_comp
      h2.hasFDerivAt).differentiableAt
  let evW : (E →L[ℝ] (RealFiberSpace m →L[ℝ] RealFiberSpace m)) →L[ℝ]
      (RealFiberSpace m →L[ℝ] RealFiberSpace m) := ContinuousLinearMap.apply ℝ _ w
  have hev : HasFDerivAt (fun y ↦ realBerryConnection Ψ y w)
      (evW.comp (fderiv ℝ (realBerryConnectionCLM Ψ) x)) x := by
    simpa [Function.comp_def, evW] using evW.hasFDerivAt.comp x hdiffA.hasFDerivAt
  have hlhs : fderiv ℝ (realBerryConnectionCLM Ψ) x v w =
      fderiv ℝ (fun y ↦ (Ψ y).adjoint ∘L fderiv ℝ Ψ y w) x v := by
    simpa [evW, realBerryConnection_def] using (congrArg (fun T : E →L[ℝ] _ ↦ T v) hev.fderiv).symm
  let evW' : (E →L[ℝ] (RealFiberSpace m →L[ℝ] H)) →L[ℝ] (RealFiberSpace m →L[ℝ] H) :=
    ContinuousLinearMap.apply ℝ _ w
  have hdW : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y w) (evW'.comp (fderiv ℝ (fderiv ℝ Ψ) x)) x :=
    evW'.hasFDerivAt.comp x h2.hasFDerivAt
  rw [hlhs, fderiv_real_comp_clm_apply hAdj_diff hdW.differentiableAt v,
    fderiv_real_adjoint_apply hΨ_diff v, hdW.fderiv]
  rfl

/-- Real-case Proposition 6 (frame side): for a `C²` real local orthonormal frame `Ψ` of `P` on
open `U`, `F = Ψ* (P [dP, dP] P) Ψ`. -/
theorem realBerryCurvature_eq_frame_projectionCurvature {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (v w : E) :
    realBerryCurvature Ψ.frame x v w =
      (Ψ.frame x).adjoint ∘L realProjectionCurvature P x v w ∘L Ψ.frame x := by
  have hid : (1 : RealFiberSpace m →L[ℝ] RealFiberSpace m) = ContinuousLinearMap.id ℝ _ := rfl
  have hΨ_diff : DifferentiableAt ℝ Ψ.frame x := hΨ.differentiableAt (by decide)
  have hAdj_diff : DifferentiableAt ℝ (fun y ↦ (Ψ.frame y).adjoint) x :=
    (contDiffAt_real_adjoint_clm hΨ).differentiableAt (by decide)
  have hdA : fderiv ℝ (realBerryConnectionCLM Ψ.frame) x v w -
      fderiv ℝ (realBerryConnectionCLM Ψ.frame) x w v =
      (fderiv ℝ Ψ.frame x v).adjoint ∘L fderiv ℝ Ψ.frame x w -
        (fderiv ℝ Ψ.frame x w).adjoint ∘L fderiv ℝ Ψ.frame x v := by
    rw [fderiv_realBerryConnectionCLM_apply hΨ v w, fderiv_realBerryConnectionCLM_apply hΨ w v,
      hΨ.isSymmSndFDerivAt (by simp) v w]; abel
  have hAA : ∀ u₁ u₂ : E,
      realBerryConnection Ψ.frame x u₁ ∘L realBerryConnection Ψ.frame x u₂ =
        -((fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂) := fun u₁ u₂ ↦ by
    have hskew := realBerryConnection_adjoint_eq_neg Ψ hU hx hΨ_diff u₁
    have hA1 : realBerryConnection Ψ.frame x u₁ =
        -((fderiv ℝ Ψ.frame x u₁).adjoint ∘L Ψ.frame x) := by
      rw [← neg_neg (realBerryConnection Ψ.frame x u₁), ← hskew, realBerryConnection_def,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [hA1, realBerryConnection_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (Ψ.frame x) (Ψ.frame x).adjoint, Ψ.self_comp_adjoint x hx]
  have hdP : ∀ u : E, fderiv ℝ P x u =
      fderiv ℝ Ψ.frame x u ∘L (Ψ.frame x).adjoint +
        Ψ.frame x ∘L (fderiv ℝ Ψ.frame x u).adjoint := fun u ↦ by
    have hP_ev : (fun y ↦ Ψ.frame y ∘L (Ψ.frame y).adjoint) =ᶠ[𝓝 x] P :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ Ψ.self_comp_adjoint y hy
    rw [← hP_ev.fderiv_eq, fderiv_real_comp_clm_apply hΨ_diff hAdj_diff u,
      fderiv_real_adjoint_apply hΨ_diff u]
  have hterm : ∀ u₁ u₂ : E,
      (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ ∘L fderiv ℝ P x u₂ ∘L Ψ.frame x =
        (fderiv ℝ Ψ.frame x u₁).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
          (fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂ := fun u₁ u₂ ↦ by
    have hleft : (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ =
        realBerryConnection Ψ.frame x u₁ ∘L (Ψ.frame x).adjoint +
          (fderiv ℝ Ψ.frame x u₁).adjoint := by
      rw [hdP u₁, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx, hid,
        ContinuousLinearMap.id_comp, realBerryConnection_def]
    have hright : fderiv ℝ P x u₂ ∘L Ψ.frame x =
        fderiv ℝ Ψ.frame x u₂ - Ψ.frame x ∘L realBerryConnection Ψ.frame x u₂ := by
      have h1 : (fderiv ℝ Ψ.frame x u₂).adjoint ∘L Ψ.frame x =
          -realBerryConnection Ψ.frame x u₂ := by
        rw [← realBerryConnection_adjoint_eq_neg Ψ hU hx hΨ_diff u₂, realBerryConnection_def,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [hdP u₂, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx, hid,
        ContinuousLinearMap.comp_id, h1, ContinuousLinearMap.comp_neg, ← sub_eq_add_neg]
    calc (Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁ ∘L fderiv ℝ P x u₂ ∘L Ψ.frame x
        = ((Ψ.frame x).adjoint ∘L fderiv ℝ P x u₁) ∘L (fderiv ℝ P x u₂ ∘L Ψ.frame x) := by
            simp [ContinuousLinearMap.comp_assoc]
      _ = (realBerryConnection Ψ.frame x u₁ ∘L (Ψ.frame x).adjoint +
              (fderiv ℝ Ψ.frame x u₁).adjoint) ∘L
            (fderiv ℝ Ψ.frame x u₂ - Ψ.frame x ∘L realBerryConnection Ψ.frame x u₂) := by
            rw [hleft, hright]
      _ = (fderiv ℝ Ψ.frame x u₁).adjoint ∘L fderiv ℝ Ψ.frame x u₂ -
            (fderiv ℝ Ψ.frame x u₁).adjoint ∘L P x ∘L fderiv ℝ Ψ.frame x u₂ := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.comp_assoc, realBerryConnection_def]
            rw [← ContinuousLinearMap.comp_assoc (Ψ.frame x).adjoint (Ψ.frame x),
              Ψ.adjoint_comp_self x hx, hid, ContinuousLinearMap.id_comp,
              ← ContinuousLinearMap.comp_assoc (Ψ.frame x) (Ψ.frame x).adjoint,
              Ψ.self_comp_adjoint x hx]
            abel
  have hΨP : (Ψ.frame x).adjoint ∘L P x = (Ψ.frame x).adjoint := by
    rw [← Ψ.self_comp_adjoint x hx, ← ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
      hid, ContinuousLinearMap.id_comp]
  have hrhs : (Ψ.frame x).adjoint ∘L realProjectionCurvature P x v w ∘L Ψ.frame x =
      (Ψ.frame x).adjoint ∘L fderiv ℝ P x v ∘L fderiv ℝ P x w ∘L Ψ.frame x -
        (Ψ.frame x).adjoint ∘L fderiv ℝ P x w ∘L fderiv ℝ P x v ∘L Ψ.frame x := by
    rw [realProjectionCurvature_def]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, Ψ.proj_comp_frame hx]
    simp only [← ContinuousLinearMap.comp_assoc (Ψ.frame x).adjoint (P x), hΨP]
  rw [realBerryCurvature_def, hdA, hAA v w, hAA w v, hrhs, hterm v w, hterm w v]; abel

/-- Skew-adjointness of the real Berry curvature `F(v, w)* = -F(v, w)` (`o(m)`-valued `2`-form). -/
theorem realBerryCurvature_adjoint_eq_neg {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (v w : E) :
    (realBerryCurvature Ψ.frame x v w).adjoint = -realBerryCurvature Ψ.frame x v w := by
  have hP_ev : (fun y ↦ Ψ.frame y ∘L (Ψ.frame y).adjoint) =ᶠ[𝓝 x] P :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ Ψ.self_comp_adjoint y hy
  have hP_diff : DifferentiableAt ℝ P x :=
    ((contDiffAt_real_comp_clm hΨ (contDiffAt_real_adjoint_clm hΨ)).differentiableAt
      (by decide)).congr_of_eventuallyEq hP_ev.symm
  have hPx : (P x).adjoint = P x := by
    have := Ψ.isSelfAdjoint_proj hx
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
  have hdP_sa : ∀ u : E, (fderiv ℝ P x u).adjoint = fderiv ℝ P x u := fun u ↦ by
    have hev : (fun y ↦ (P y).adjoint) =ᶠ[𝓝 x] P :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
        have := Ψ.isSelfAdjoint_proj hy
        rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
    rw [← fderiv_real_adjoint_apply hP_diff u, hev.fderiv_eq]
  have hProj : (realProjectionCurvature P x v w).adjoint = -realProjectionCurvature P x v w := by
    rw [realProjectionCurvature_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, hPx, hdP_sa v, hdP_sa w,
      ← neg_sub (fderiv ℝ P x v ∘L fderiv ℝ P x w), ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
  rw [realBerryCurvature_eq_frame_projectionCurvature Ψ hU hx hΨ v w,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hProj, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]

/-- Orthogonal (`O(m)`) gauge covariance of the real Berry curvature under `Ψ' = Ψ g`:
`F' = g* F g`. -/
theorem realBerryCurvature_gaugeTransform {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) (g : E → RealFiberSpace m →L[ℝ] RealFiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : ContDiffAt ℝ 2 Ψ.frame x) (hg_cd : ContDiffAt ℝ 2 g x) (v w : E) :
    realBerryCurvature (Ψ.gaugeTransform g hg).frame x v w =
      (g x).adjoint ∘L realBerryCurvature Ψ.frame x v w ∘L g x := by
  have hΨ'_cd : ContDiffAt ℝ 2 (Ψ.gaugeTransform g hg).frame x := by
    rw [show (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y from
      funext (Ψ.gaugeTransform_frame g hg)]
    exact contDiffAt_real_comp_clm hΨ hg_cd
  rw [realBerryCurvature_eq_frame_projectionCurvature (Ψ.gaugeTransform g hg) hU hx hΨ'_cd v w,
    realBerryCurvature_eq_frame_projectionCurvature Ψ hU hx hΨ v w,
    RealLocalOrthonormalFrame.gaugeTransform_frame, ContinuousLinearMap.adjoint_comp]
  simp [ContinuousLinearMap.comp_assoc]

end RealCurvature

section GLCurvature

/-- Curvature `2`-form `F(v, w) = dA(v, w) + [A(v), A(w)]` of a general connection `1`-form
`A : E → E →L[ℝ] (ℂ^m →L[ℂ] ℂ^m)` (Appendix A). -/
noncomputable def connectionCurvature {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) (x v w : E) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  fderiv ℝ A x v w - fderiv ℝ A x w v + (A x v ∘L A x w - A x w ∘L A x v)

theorem connectionCurvature_def {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) (x v w : E) :
    connectionCurvature A x v w =
      fderiv ℝ A x v w - fderiv ℝ A x w v + (A x v ∘L A x w - A x w ∘L A x v) := by
  rfl

/-- General `GL(m, ℂ)` gauge covariance of curvature: under `A' = g⁻¹ A g + g⁻¹ dg`, the
curvature transforms as `F' = g⁻¹ F g` (Appendix A). -/
theorem glCurvature_gaugeTransform {m : ℕ} {U : Set E}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m))
    (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, gInv y ∘L g y = 1 ∧ g y ∘L gInv y = 1)
    (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hA : DifferentiableAt ℝ A x) (hg_cd : ContDiffAt ℝ 2 g x)
    (hgInv_diff : DifferentiableAt ℝ gInv x) (v w : E) :
    connectionCurvature (glGaugeTransformConnectionCLM A g gInv) x v w =
      gInv x ∘L connectionCurvature A x v w ∘L g x := by
  set A' := glGaugeTransformConnectionCLM A g gInv
  have hid : (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ := rfl
  have hg_diff : DifferentiableAt ℝ g x := hg_cd.differentiableAt (by decide)
  have hdg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg_cd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hA'_diff : DifferentiableAt ℝ A' x := by
    let B := compBilinCLM (F := FiberSpace m) (G := FiberSpace m) (K := FiberSpace m)
    have heq : A' = fun y ↦ (B (gInv y) ∘L B.flip (g y)) ∘L A y + B (gInv y) ∘L fderiv ℝ g y := by
      funext y; ext u ξ
      simp only [A', add_apply, glGaugeTransformConnectionCLM_apply, glGaugeTransformConnection_def]
      rfl
    rw [heq]
    have hL : DifferentiableAt ℝ (fun y ↦ B (gInv y)) x := B.differentiableAt.comp x hgInv_diff
    have hR : DifferentiableAt ℝ (fun y ↦ B.flip (g y)) x := B.flip.differentiableAt.comp x hg_diff
    have hLR := (hL.hasFDerivAt.clm_comp hR.hasFDerivAt).clm_comp hA.hasFDerivAt
    exact hLR.differentiableAt.fun_add
      (hL.hasFDerivAt.clm_comp hdg_diff.hasFDerivAt).differentiableAt
  have hdgInv : ∀ u : E, fderiv ℝ gInv x u = -(gInv x ∘L fderiv ℝ g x u ∘L gInv x) := fun u ↦ by
    have hev : (fun y ↦ gInv y ∘L g y) =ᶠ[𝓝 x] fun _ ↦ (1 : FiberSpace m →L[ℂ] FiberSpace m) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (hg y hy).1
    have hzero : fderiv ℝ gInv x u ∘L g x + gInv x ∘L fderiv ℝ g x u = 0 := by
      rw [← fderiv_comp_clm_apply hgInv_diff hg_diff u, hev.fderiv_eq, fderiv_const_apply]; rfl
    have hmul := congrArg (fun T ↦ T ∘L gInv x) hzero
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_assoc, (hg x hx).2, hid, ContinuousLinearMap.comp_id] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hpair : ∀ u₁ u₂ : E,
      fderiv ℝ A' x u₁ u₂ + A' x u₁ ∘L A' x u₂ =
        gInv x ∘L fderiv ℝ A x u₁ u₂ ∘L g x + gInv x ∘L A x u₁ ∘L A x u₂ ∘L g x +
          gInv x ∘L A x u₂ ∘L fderiv ℝ g x u₁ + gInv x ∘L A x u₁ ∘L fderiv ℝ g x u₂ +
          gInv x ∘L fderiv ℝ (fderiv ℝ g) x u₁ u₂ := fun u₁ u₂ ↦ by
    let ev₂ : (E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) →L[ℝ]
        (FiberSpace m →L[ℂ] FiberSpace m) := ContinuousLinearMap.apply ℝ _ u₂
    have hdA'u : fderiv ℝ A' x u₁ u₂ = fderiv ℝ (fun y ↦ A' y u₂) x u₁ := by
      have hcomp := (ev₂.hasFDerivAt.comp x hA'_diff.hasFDerivAt).fderiv
      simpa [ev₂, Function.comp_def] using (congrArg (fun T : E →L[ℝ] _ ↦ T u₁) hcomp).symm
    have hdAu : HasFDerivAt (fun y ↦ A y u₂) (ev₂.comp (fderiv ℝ A x)) x :=
      ev₂.hasFDerivAt.comp x hA.hasFDerivAt
    have hddgu : HasFDerivAt (fun y ↦ fderiv ℝ g y u₂) (ev₂.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev₂.hasFDerivAt.comp x hdg_diff.hasFDerivAt
    have hfun : (fun y ↦ A' y u₂) = fun y ↦ gInv y ∘L (A y u₂ ∘L g y + fderiv ℝ g y u₂) := by
      funext y
      simp only [A', glGaugeTransformConnectionCLM_apply, glGaugeTransformConnection_def,
        ContinuousLinearMap.comp_add]
    have hAg_diff : DifferentiableAt ℝ (fun y ↦ A y u₂ ∘L g y) x := by
      obtain ⟨_, hD, _⟩ := hasFDerivAt_comp_clm hdAu hg_diff.hasFDerivAt
      exact hD.differentiableAt
    have hd1 : fderiv ℝ A' x u₁ u₂ =
        -(gInv x ∘L fderiv ℝ g x u₁ ∘L gInv x ∘L A x u₂ ∘L g x) -
          (gInv x ∘L fderiv ℝ g x u₁ ∘L gInv x ∘L fderiv ℝ g x u₂) +
          gInv x ∘L fderiv ℝ A x u₁ u₂ ∘L g x + gInv x ∘L A x u₂ ∘L fderiv ℝ g x u₁ +
          gInv x ∘L fderiv ℝ (fderiv ℝ g) x u₁ u₂ := by
      rw [hdA'u, hfun,
        fderiv_comp_clm_apply hgInv_diff (hAg_diff.fun_add hddgu.differentiableAt) u₁,
        fderiv_fun_add hAg_diff hddgu.differentiableAt, add_apply,
        fderiv_comp_clm_apply hdAu.differentiableAt hg_diff u₁, hdAu.fderiv, hddgu.fderiv,
        hdgInv u₁]
      change -(gInv x ∘L fderiv ℝ g x u₁ ∘L gInv x) ∘L (A x u₂ ∘L g x + fderiv ℝ g x u₂) +
          gInv x ∘L (fderiv ℝ A x u₁ u₂ ∘L g x + A x u₂ ∘L fderiv ℝ g x u₁ +
            fderiv ℝ (fderiv ℝ g) x u₁ u₂) = _
      simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]
      abel
    have hAA' : A' x u₁ ∘L A' x u₂ =
        gInv x ∘L A x u₁ ∘L A x u₂ ∘L g x + gInv x ∘L A x u₁ ∘L fderiv ℝ g x u₂ +
          gInv x ∘L fderiv ℝ g x u₁ ∘L gInv x ∘L A x u₂ ∘L g x +
          gInv x ∘L fderiv ℝ g x u₁ ∘L gInv x ∘L fderiv ℝ g x u₂ := by
      simp only [A', glGaugeTransformConnectionCLM_apply, glGaugeTransformConnection_def,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]
      have h1 : ∀ T : FiberSpace m →L[ℂ] FiberSpace m, g x ∘L gInv x ∘L T = T := fun T ↦ by
        rw [← ContinuousLinearMap.comp_assoc (g x) (gInv x), (hg x hx).2, hid,
          ContinuousLinearMap.id_comp]
      rw [h1 (A x u₂ ∘L g x), h1 (fderiv ℝ g x u₂)]; abel
    rw [hd1, hAA']; abel
  have hsplit : connectionCurvature A' x v w =
      (fderiv ℝ A' x v w + A' x v ∘L A' x w) - (fderiv ℝ A' x w v + A' x w ∘L A' x v) := by
    rw [connectionCurvature_def]; abel
  rw [hsplit, hpair v w, hpair w v, hg_cd.isSymmSndFDerivAt (by simp) v w, connectionCurvature_def]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
  abel

end GLCurvature

end RealAndGLCurvature

end

end Papers.arxiv_2605_28326
