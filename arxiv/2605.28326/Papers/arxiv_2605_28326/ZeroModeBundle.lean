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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Papers.arxiv_2605_28326.RieszProjection
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Hodge Zero-Mode Vector Bundle, Natural Connection, and Berry Connection

Formalizes the zero-mode vector bundle over a regular region, constancy of the zero-mode
multiplicity on connected regular regions, the natural projected connection (both in ambient
Fréchet-derivative form and as a Mathlib `CovariantDerivative` on the `C^r` zero-mode subbundle),
local orthonormal frames (including their `C^r` local existence via Gram–Schmidt), the complex
`u(m)`/`U(m)` and real `o(m)`/`O(m)` Berry connection `1`-forms `A = Ψ* dΨ`, their skew-adjointness
`A* = -A`, and their unitary, orthogonal, and general `GL(m, ℂ)` gauge transformation laws
`A' = g⁻¹ A g + g⁻¹ dg` from arXiv:2605.28326v1 (§3.2, §3.3, Appendix A).

All proofs rely only on standard Lean axioms.
-/

open Bundle Filter InnerProductSpace Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2605_28326

public section

/-! ## Zero-Mode Bundle and Local `C^r` Frames -/

section ZeroModeBundle

variable {E : Type*} [NormedAddCommGroup E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The fiber of the Hodge zero-mode bundle at `x ∈ U`, realized as a complex subspace of the
trivial Hilbert-space bundle `Bundle.Trivial U H`. -/
def zeroModeFiber (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E) (x : U) :
    Submodule ℂ (Bundle.Trivial U H x) :=
  LinearMap.ker (L x.1).toLinearMap

theorem zeroModeFiber_def (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E) (x : U) :
    zeroModeFiber L U x = LinearMap.ker (L x.1).toLinearMap := by rfl

@[simp]
theorem mem_zeroModeFiber_iff (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E) (x : U)
    (v : Bundle.Trivial U H x) :
    v ∈ zeroModeFiber L U x ↔ L x.1 v = 0 := by
  rfl

section FiniteDim

variable [FiniteDimensional ℂ H]

/-- On any point with a spectral gap, the zero-mode fiber coincides with the range of the Riesz
zero-mode projection `E_0(x) = Im P_0(x)`. -/
theorem zeroModeFiber_eq_range_projection [CompleteSpace H] {L : E → H →L[ℂ] H}
    {U : TopologicalSpace.Opens E} {γ : ℝ} {x : U} (hL : HasSpectralGap (L x.1) γ) :
    zeroModeFiber L U x = LinearMap.range (rieszZeroProjection (L x.1) γ).toLinearMap := by
  rw [zeroModeFiber_def, rieszZeroProjection_eq_starProjection hL]
  exact (Submodule.range_starProjection (LinearMap.ker (L x.1).toLinearMap)).symm

private lemma starProjection_injOn_of_norm_sub_lt_one {K₁ K₂ : Submodule ℂ H}
    (h : ‖K₂.starProjection - K₁.starProjection‖ < 1) :
    Set.InjOn K₂.starProjection (K₁ : Set H) := by
  intro u hu v hv huv
  have hmem : u - v ∈ K₁ := K₁.sub_mem hu hv
  have hzero : K₂.starProjection (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hnorm : ‖u - v‖ ≤ ‖K₂.starProjection - K₁.starProjection‖ * ‖u - v‖ := by
    calc ‖u - v‖
        = ‖-(K₂.starProjection - K₁.starProjection) (u - v)‖ := by
          simp [hzero, Submodule.starProjection_eq_self_iff.mpr hmem]
      _ = ‖(K₂.starProjection - K₁.starProjection) (u - v)‖ := norm_neg _
      _ ≤ ‖K₂.starProjection - K₁.starProjection‖ * ‖u - v‖ :=
          ContinuousLinearMap.le_opNorm _ _
  by_contra hne
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

private lemma finrank_le_of_norm_starProjection_sub_lt_one {K₁ K₂ : Submodule ℂ H}
    (h : ‖K₂.starProjection - K₁.starProjection‖ < 1) :
    Module.finrank ℂ K₁ ≤ Module.finrank ℂ K₂ := by
  let f : K₁ →ₗ[ℂ] K₂ := K₂.orthogonalProjectionOnto.toLinearMap.comp K₁.subtype
  have hfinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply starProjection_injOn_of_norm_sub_lt_one h u.2 v.2
    have hval := congrArg Subtype.val huv
    simpa only [f, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
      Submodule.coe_orthogonalProjectionOnto_apply] using hval
  exact LinearMap.finrank_le_finrank_of_injective hfinj

private lemma finrank_eq_of_norm_starProjection_sub_lt_one {K₁ K₂ : Submodule ℂ H}
    (h : ‖K₂.starProjection - K₁.starProjection‖ < 1) :
    Module.finrank ℂ K₁ = Module.finrank ℂ K₂ := by
  refine le_antisymm (finrank_le_of_norm_starProjection_sub_lt_one h) ?_
  apply finrank_le_of_norm_starProjection_sub_lt_one
  rwa [norm_sub_rev]

private lemma linearIndependent_starProjection_basis {K₁ K₂ : Submodule ℂ H} {m : ℕ}
    (b : Module.Basis (Fin m) ℂ K₁) (h : ‖K₂.starProjection - K₁.starProjection‖ < 1) :
    LinearIndependent ℂ (fun i : Fin m ↦ K₂.starProjection (b i : H)) := by
  have hli : LinearIndependent ℂ (fun i : Fin m ↦ (b i : H)) :=
    b.linearIndependent.map' K₁.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hker : Disjoint (Submodule.span ℂ (Set.range fun i : Fin m ↦ (b i : H)))
      (LinearMap.ker K₂.starProjection.toLinearMap) := by
    rw [Submodule.disjoint_def]
    intro v hvS hvK
    have hvK₁ : v ∈ K₁ := by
      have hspan : Submodule.span ℂ (Set.range fun i : Fin m ↦ (b i : H)) ≤ K₁ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (b i).2
      exact hspan hvS
    have hv0 : K₂.starProjection v = 0 := LinearMap.mem_ker.mp hvK
    exact starProjection_injOn_of_norm_sub_lt_one h hvK₁ K₁.zero_mem (by rw [hv0, map_zero])
  exact hli.map hker

private lemma span_starProjection_basis_eq {K₁ K₂ : Submodule ℂ H} {m : ℕ}
    (b : Module.Basis (Fin m) ℂ K₁) (hdim : Module.finrank ℂ K₂ = m)
    (h : ‖K₂.starProjection - K₁.starProjection‖ < 1) :
    Submodule.span ℂ (Set.range fun i : Fin m ↦ K₂.starProjection (b i : H)) = K₂ := by
  have hle : Submodule.span ℂ (Set.range fun i : Fin m ↦ K₂.starProjection (b i : H)) ≤ K₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.starProjection_apply_mem K₂ (b i : H)
  have hli := linearIndependent_starProjection_basis b h
  have hrank : Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun i : Fin m ↦ K₂.starProjection (b i : H))) =
      Module.finrank ℂ K₂ := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  exact Submodule.eq_of_le_of_finrank_eq hle hrank

variable [NormedSpace ℝ E] [CompleteSpace H]

/-- On a connected open set with continuous `L` and uniform spectral gap `γ`, the zero-mode
dimension `x ↦ dim_ℂ ker(L x)` is constant. -/
theorem finrank_zeroModeFiber_const_of_isPreconnected {L : E → H →L[ℂ] H} {U : Set E} {γ : ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hL : ContinuousOn L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Module.finrank ℂ (LinearMap.ker (L x).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (L y).toLinearMap) := by
  let P₀ : E → H →L[ℂ] H := fun z ↦ (LinearMap.ker (L z).toLinearMap).starProjection
  have hP_cont : ContinuousOn P₀ U := by
    simpa [P₀] using (contDiffOn_starProjection_ker (r := 0) hU (contDiffOn_zero.mpr hL)
      hgap).continuousOn
  have hloc : IsLocallyConstant
      (fun z : U ↦ Module.finrank ℂ (LinearMap.ker (L z.1).toLinearMap)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z₀
    have hcontAt : ContinuousAt (fun z : U ↦ ‖P₀ z.1 - P₀ z₀.1‖) z₀ :=
      ((hP_cont.comp_continuous continuous_subtype_val (fun z ↦ z.2)).continuousAt.sub
        continuousAt_const).norm
    have hev : ∀ᶠ z in 𝓝 z₀, ‖P₀ z.1 - P₀ z₀.1‖ < 1 :=
      hcontAt.eventually (by simpa [sub_self] using (gt_mem_nhds zero_lt_one))
    filter_upwards [hev] with z hz
    exact (finrank_eq_of_norm_starProjection_sub_lt_one hz).symm
  have hpre : IsPreconnected (Set.univ : Set U) :=
    (isPreconnected_iff_preconnectedSpace.mp hconn).isPreconnected_univ
  exact hloc.apply_eq_of_isPreconnected hpre (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)

/-- Every regular region carries local `C^r` frames of the zero-mode bundle `zeroModeFiber L U`. -/
theorem hasLocalContMDiffSubbundleFrames_zeroMode {L : E → H →L[ℂ] H}
    {U : TopologicalSpace.Opens E} {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m) :
    TauCeti.HasLocalContMDiffSubbundleFrames 𝓘(ℝ, E) (r : WithTop ℕ∞) H (Fin m)
      (zeroModeFiber L U) := by
  rcases (isRegularRegion_iff L (U : Set E) (r : WithTop ℕ∞) γ m).mp hReg with
    ⟨hopen, hL, hgap, hdim⟩
  let P₀ : E → H →L[ℂ] H := fun z ↦ (LinearMap.ker (L z).toLinearMap).starProjection
  have hP_cd : ContDiffOn ℝ (r : WithTop ℕ∞) P₀ (U : Set E) :=
    contDiffOn_starProjection_ker hopen hL hgap
  have hP_cont : Continuous (fun x : U ↦ P₀ x.1) :=
    hP_cd.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.2)
  rw [TauCeti.hasLocalContMDiffSubbundleFrames_iff]
  intro x₀
  let b : Module.Basis (Fin m) ℂ (zeroModeFiber L U x₀) :=
    Module.finBasisOfFinrankEq ℂ (zeroModeFiber L U x₀) (hdim x₀.1 x₀.2)
  let W : Set U := {x : U | ‖P₀ x.1 - P₀ x₀.1‖ < 1}
  let X : Fin m → Π x : U, Bundle.Trivial U H x := fun i x ↦ P₀ x.1 (b i : H)
  have hW_open : IsOpen W :=
    isOpen_lt ((hP_cont.sub continuous_const).norm) continuous_const
  have hx₀W : x₀ ∈ W := by simp [W]
  have hX_cd : ∀ i : Fin m, ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) (r : WithTop ℕ∞)
      (fun x : U ↦ TotalSpace.mk' H x (X i x)) W := by
    intro i x hx
    rw [contMDiffWithinAt_section_iff]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    have hres : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun z : E ↦ (P₀ z).restrictScalars ℝ) (U : Set E) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ
        ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn hP_cd
    have heval : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z : E ↦ P₀ z (b i : H)) (U : Set E) :=
      (ContinuousLinearMap.apply ℝ H (b i : H)).contDiff.comp_contDiffOn hres
    have hcmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, H) (r : WithTop ℕ∞) (fun z : E ↦ P₀ z (b i : H)) x.1 :=
      (heval.contDiffAt (hopen.mem_nhds x.2)).contMDiffAt
    exact (hcmd.comp x (contMDiff_subtype_val x)).contMDiffWithinAt
  refine ⟨W, hW_open, hx₀W, X, ?_, hX_cd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hX_cd i).continuousOn
  · intro x hx
    exact linearIndependent_starProjection_basis b hx
  · intro x hx
    exact span_starProjection_basis_eq b (hdim x.1 x.2) hx

/-- The Hodge zero-mode bundle over a regular region `U` is a topological complex vector bundle
of rank `m` (Proposition 4, topological structure). -/
theorem zeroModeBundle_vectorBundle {L : E → H →L[ℂ] H} {U : TopologicalSpace.Opens E}
    {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m) :
    let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
    let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
    VectorBundle ℂ (Fin m → ℂ) (fun x : U ↦ zeroModeFiber L U x) :=
  (hasLocalContMDiffSubbundleFrames_zeroMode hReg).vectorBundle

/-- The Hodge zero-mode bundle over a `C^r` regular region `U` is a `C^r` vector bundle of rank
`m` over `U` (Proposition 4). -/
theorem zeroModeBundle_contMDiffVectorBundle {L : E → H →L[ℂ] H} {U : TopologicalSpace.Opens E}
    {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m) :
    let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
    let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
    let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).vectorBundle
    let := VectorBundle.restrictScalars ℝ ℂ (Fin m → ℂ) (fun x : U ↦ zeroModeFiber L U x)
    ContMDiffVectorBundle (r : WithTop ℕ∞) (Fin m → ℂ) (fun x : U ↦ zeroModeFiber L U x)
      𝓘(ℝ, E) :=
  (hasLocalContMDiffSubbundleFrames_zeroMode hReg).contMDiffVectorBundle

end FiniteDim

end ZeroModeBundle

/-! ## Natural Connection on the Zero-Mode Bundle -/

section NaturalConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The natural projected connection `∇ s = P (ds)` associated with a projection family `P`,
expressed as a real continuous linear map `E →L[ℝ] H` at `x`. -/
noncomputable def naturalConnection (P : E → H →L[ℂ] H) (s : E → H) (x : E) : E →L[ℝ] H :=
  (P x).restrictScalars ℝ ∘L fderiv ℝ s x

theorem naturalConnection_def (P : E → H →L[ℂ] H) (s : E → H) (x : E) :
    naturalConnection P s x = (P x).restrictScalars ℝ ∘L fderiv ℝ s x := by rfl

@[simp]
theorem naturalConnection_apply (P : E → H →L[ℂ] H) (s : E → H) (x v : E) :
    naturalConnection P s x v = P x (fderiv ℝ s x v) := by
  rfl

/-- Values of the natural connection lie in the range of `P x`. -/
theorem naturalConnection_mem_range (P : E → H →L[ℂ] H) (s : E → H) (x v : E) :
    naturalConnection P s x v ∈ LinearMap.range (P x).toLinearMap :=
  ⟨fderiv ℝ s x v, rfl⟩

/-- Additivity of the natural connection on differentiable sections (Proposition 5). -/
theorem naturalConnection_add (P : E → H →L[ℂ] H) {s₁ s₂ : E → H} {x : E}
    (hs₁ : DifferentiableAt ℝ s₁ x) (hs₂ : DifferentiableAt ℝ s₂ x) :
    naturalConnection P (s₁ + s₂) x = naturalConnection P s₁ x + naturalConnection P s₂ x := by
  ext v
  simp only [naturalConnection_apply, add_apply]
  rw [fderiv_add hs₁ hs₂, add_apply, map_add]

/-- Complex scalar homogeneity of the natural connection (Proposition 5). -/
theorem naturalConnection_smul_const (P : E → H →L[ℂ] H) (c : ℂ) (s : E → H) (x : E) :
    naturalConnection P (fun y ↦ c • s y) x = c • naturalConnection P s x := by
  ext v
  simp only [naturalConnection_apply, smul_apply]
  rw [show (fun y ↦ c • s y) = c • s from rfl, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    map_smul]

/-- Real scalar homogeneity of the natural connection (Proposition 5). -/
theorem naturalConnection_smul_const_real (P : E → H →L[ℂ] H) (c : ℝ) (s : E → H) (x : E) :
    naturalConnection P (fun y ↦ c • s y) x = c • naturalConnection P s x := by
  ext v
  simp only [naturalConnection_apply, smul_apply]
  rw [show (fun y ↦ c • s y) = c • s from rfl, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    show P x (c • fderiv ℝ s x v) = ((P x).restrictScalars ℝ) (c • fderiv ℝ s x v) from rfl,
    map_smul]
  rfl

/-- Complex Leibniz rule `∇(fs) = (df) s + f ∇s` for the natural connection (Proposition 5). -/
theorem naturalConnection_leibniz (P : E → H →L[ℂ] H) {f : E → ℂ} {s : E → H} {x : E}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) (hPs : P x (s x) = s x)
    (v : E) :
    naturalConnection P (fun y ↦ f y • s y) x v =
      (fderiv ℝ f x v) • s x + f x • naturalConnection P s x v := by
  have hfd : HasFDerivAt (fun y ↦ f y • s y)
      (f x • fderiv ℝ s x + (fderiv ℝ f x).smulRight (s x)) x :=
    hf.hasFDerivAt.smul hs.hasFDerivAt
  rw [naturalConnection_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hPs,
    naturalConnection_apply]
  exact add_comm _ _

/-- Real Leibniz rule `∇(fs) = (df) s + f ∇s` for the natural connection (Proposition 5). -/
theorem naturalConnection_leibniz_real (P : E → H →L[ℂ] H) {f : E → ℝ} {s : E → H} {x : E}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) (hPs : P x (s x) = s x)
    (v : E) :
    naturalConnection P (fun y ↦ f y • s y) x v =
      (fderiv ℝ f x v) • s x + f x • naturalConnection P s x v := by
  have hfd : HasFDerivAt (fun y ↦ f y • s y)
      (f x • fderiv ℝ s x + (fderiv ℝ f x).smulRight (s x)) x :=
    hf.hasFDerivAt.smul hs.hasFDerivAt
  rw [naturalConnection_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
    naturalConnection_apply]
  have h1 : P x (f x • fderiv ℝ s x v) = f x • P x (fderiv ℝ s x v) :=
    ((P x).restrictScalars ℝ).map_smul (f x) (fderiv ℝ s x v)
  have h2 : P x ((fderiv ℝ f x v) • s x) = (fderiv ℝ f x v) • s x := by
    rw [show P x ((fderiv ℝ f x v) • s x) =
      ((P x).restrictScalars ℝ) ((fderiv ℝ f x v) • s x) from rfl, map_smul]
    exact congrArg ((fderiv ℝ f x v) • ·) hPs
  rw [h1, h2, add_comm]

section SubbundleCovariantDeriv

variable [FiniteDimensional ℂ H]

/-- The intrinsic projected covariant derivative on sections of the zero-mode bundle
`zeroModeFiber L U → U`, obtained by taking the manifold derivative of the ambient section
and projecting orthogonally onto `zeroModeFiber L U x`. -/
noncomputable def zeroModeCovariantDeriv (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E)
    (σ : Π x : U, zeroModeFiber L U x) (x : U) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] zeroModeFiber L U x :=
  ((zeroModeFiber L U x).orthogonalProjectionOnto.restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (σ y : H)) x)

theorem zeroModeCovariantDeriv_def (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E)
    (σ : Π x : U, zeroModeFiber L U x) (x : U) :
    zeroModeCovariantDeriv L U σ x =
      ((zeroModeFiber L U x).orthogonalProjectionOnto.restrictScalars ℝ).comp
        (mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (σ y : H)) x) := by rfl

@[simp]
theorem zeroModeCovariantDeriv_apply (L : E → H →L[ℂ] H) (U : TopologicalSpace.Opens E)
    (σ : Π x : U, zeroModeFiber L U x) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    zeroModeCovariantDeriv L U σ x v =
      (zeroModeFiber L U x).orthogonalProjectionOnto
        (mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (σ y : H)) x v) := by
  rfl

variable [CompleteSpace H]

private lemma mdifferentiableAt_coe_of_section {L : E → H →L[ℂ] H} {U : TopologicalSpace.Opens E}
    {r : ℕ∞} {γ : ℝ} {m : ℕ} (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m)
    (hr : 1 ≤ r) {σ : Π x : U, zeroModeFiber L U x} {x : U}
    (hσ : let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
      let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fin m → ℂ))
        (fun y : U ↦ (TotalSpace.mk' (Fin m → ℂ) y (σ y) :
          TotalSpace (Fin m → ℂ) (fun z : U ↦ zeroModeFiber L U z))) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, H) (fun y : U ↦ (σ y : H)) x := by
  let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
  let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ (Fin m → ℂ) (fun y : U ↦ zeroModeFiber L U y)
  have hr_ne : (r : WithTop ℕ∞) ≠ 0 := by
    have hr' : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact ne_of_gt (lt_of_lt_of_le (by decide) hr')
  have hinc := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).contMDiff_totalSpace_inclusion
  have hmd_inc : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, Fin m → ℂ)) (𝓘(ℝ, E).prod 𝓘(ℝ, H))
      (fun v : TotalSpace (Fin m → ℂ) (fun y : U ↦ zeroModeFiber L U y) ↦
        (⟨v.proj, v.2⟩ : TotalSpace H (Bundle.Trivial U H))) (TotalSpace.mk' (Fin m → ℂ) x (σ x)) :=
    (hinc _).mdifferentiableAt hr_ne
  have hcomp : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, H))
      (fun y : U ↦ (⟨y, (σ y : H)⟩ : TotalSpace H (Bundle.Trivial U H))) x :=
    hmd_inc.comp x hσ
  simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] using hcomp

/-- On any `C^r` (`r ≥ 1`) regular region, `zeroModeCovariantDeriv` satisfies Mathlib's
`IsCovariantDerivativeOn` axioms on the `C^r` zero-mode vector bundle (Proposition 5). -/
theorem isCovariantDerivativeOn_zeroModeCovariantDeriv {L : E → H →L[ℂ] H}
    {U : TopologicalSpace.Opens E} {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m) (hr : 1 ≤ r) :
    let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
    let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (Fin m → ℂ) (zeroModeCovariantDeriv L U) Set.univ := by
  let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
  let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
  refine ⟨?_, ?_⟩
  · intro σ σ' x hσ hσ' _
    have h₁ := mdifferentiableAt_coe_of_section hReg hr hσ
    have h₂ := mdifferentiableAt_coe_of_section hReg hr hσ'
    ext v
    simp only [zeroModeCovariantDeriv_apply, add_apply]
    have hsum : (fun y : U ↦ ((σ + σ') y : H)) =
        (fun y : U ↦ (σ y : H)) + (fun y : U ↦ (σ' y : H)) := rfl
    rw [hsum, mvfderiv_add h₁ h₂, add_apply, map_add]
  · intro σ g x hσ hg _
    have h₁ := mdifferentiableAt_coe_of_section hReg hr hσ
    ext v
    simp only [zeroModeCovariantDeriv_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have hsm : (fun y : U ↦ ((g • σ) y : H)) = g • (fun y : U ↦ (σ y : H)) := rfl
    rw [hsm, mvfderiv_smul hg h₁]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add]
    have hproj_smul : ∀ (a : ℝ) (w : H),
        (zeroModeFiber L U x).orthogonalProjectionOnto (a • w) =
          a • (zeroModeFiber L U x).orthogonalProjectionOnto w := fun a w ↦
      ((zeroModeFiber L U x).orthogonalProjectionOnto.restrictScalars ℝ).map_smul a w
    rw [hproj_smul, hproj_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The natural projected connection packaged as a canonical Mathlib `CovariantDerivative` on the
zero-mode vector bundle (Proposition 5). -/
noncomputable def zeroModeCovariantDerivative {L : E → H →L[ℂ] H}
    {U : TopologicalSpace.Opens E} {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L (U : Set E) (r : WithTop ℕ∞) γ m) (hr : 1 ≤ r) :
    let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
    let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
    CovariantDerivative 𝓘(ℝ, E) (Fin m → ℂ) (fun x : U ↦ zeroModeFiber L U x) :=
  let := TauCeti.subbundleTopology H (F' := Fin m → ℂ) (zeroModeFiber L U)
  let := (hasLocalContMDiffSubbundleFrames_zeroMode hReg).fiberBundle
  { toFun := zeroModeCovariantDeriv L U
    isCovariantDerivativeOnUniv := isCovariantDerivativeOn_zeroModeCovariantDeriv hReg hr }

end SubbundleCovariantDeriv

end NaturalConnection

/-! ## Local Orthonormal Frames and Berry Connection -/

section BerryConnection

variable {E : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The canonical `m`-dimensional complex Hilbert model space `ℂ^m`. -/
abbrev FiberSpace (m : ℕ) := EuclideanSpace ℂ (Fin m)

section FrameAlgebra

variable [CompleteSpace H]

/-- A local orthonormal frame `Ψ : U → (ℂ^m →L[ℂ] H)` for a projection family `P` on `U`,
satisfying `Ψ* Ψ = I_m` and `Ψ Ψ* = P`. -/
structure LocalOrthonormalFrame (P : E → H →L[ℂ] H) (U : Set E) (m : ℕ) where
  /-- The column-operator map `x ↦ Ψ(x) : ℂ^m →L[ℂ] H`. -/
  frame : E → FiberSpace m →L[ℂ] H
  /-- Orthonormality `Ψ(x)* Ψ(x) = I_m` on `U`. -/
  adjoint_comp_self : ∀ x ∈ U, (frame x).adjoint ∘L frame x = 1
  /-- Projection factorization `Ψ(x) Ψ(x)* = P(x)` on `U`. -/
  self_comp_adjoint : ∀ x ∈ U, frame x ∘L (frame x).adjoint = P x

namespace LocalOrthonormalFrame

variable {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}

/-- Every projection admitting a local orthonormal frame is idempotent on `U`. -/
theorem isIdempotent_proj (Ψ : LocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U) :
    P x ∘L P x = P x := by
  calc P x ∘L P x
      = (Ψ.frame x ∘L (Ψ.frame x).adjoint) ∘L (Ψ.frame x ∘L (Ψ.frame x).adjoint) := by
        rw [Ψ.self_comp_adjoint x hx]
    _ = Ψ.frame x ∘L (((Ψ.frame x).adjoint ∘L Ψ.frame x) ∘L (Ψ.frame x).adjoint) := by
        simp [ContinuousLinearMap.comp_assoc]
    _ = Ψ.frame x ∘L (Ψ.frame x).adjoint := by
        rw [Ψ.adjoint_comp_self x hx,
          show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
          ContinuousLinearMap.id_comp]
    _ = P x := Ψ.self_comp_adjoint x hx

/-- Every projection admitting a local orthonormal frame is self-adjoint on `U`. -/
theorem isSelfAdjoint_proj (Ψ : LocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U) :
    IsSelfAdjoint (P x) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← Ψ.self_comp_adjoint x hx,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- The projection acts as the identity on the frame: `P(x) Ψ(x) = Ψ(x)`. -/
theorem proj_comp_frame (Ψ : LocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U) :
    P x ∘L Ψ.frame x = Ψ.frame x := by
  rw [← Ψ.self_comp_adjoint x hx, ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
    ContinuousLinearMap.comp_id]

/-- Every vector `Ψ(x) ξ` lies in the range of `P(x)`. -/
theorem apply_mem_range (Ψ : LocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U)
    (ξ : FiberSpace m) :
    Ψ.frame x ξ ∈ LinearMap.range (P x).toLinearMap := by
  refine ⟨Ψ.frame x ξ, ?_⟩
  exact congrArg (fun T : FiberSpace m →L[ℂ] H ↦ T ξ) (Ψ.proj_comp_frame hx)

/-- Unitary gauge transformation `Ψ'(x) = Ψ(x) g(x)` of a local orthonormal frame. -/
noncomputable def gaugeTransform (Ψ : LocalOrthonormalFrame P U m)
    (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) :
    LocalOrthonormalFrame P U m where
  frame y := Ψ.frame y ∘L g y
  adjoint_comp_self y hy := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (Ψ.frame y).adjoint, Ψ.adjoint_comp_self y hy]
    change (g y).adjoint * (1 * g y) = 1
    rw [one_mul]
    exact (hg y hy).1
  self_comp_adjoint y hy := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (g y), (hg y hy).2,
      show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
      ContinuousLinearMap.id_comp, Ψ.self_comp_adjoint y hy]

@[simp]
theorem gaugeTransform_frame (Ψ : LocalOrthonormalFrame P U m)
    (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) (y : E) :
    (Ψ.gaugeTransform g hg).frame y = Ψ.frame y ∘L g y := by rfl

end LocalOrthonormalFrame

end FrameAlgebra

section FrameExistenceAndBerry

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def frameCLMOfVectors {m : ℕ} (u : Fin m → H) : FiberSpace m →L[ℂ] H :=
  ∑ i : Fin m, (EuclideanSpace.proj i : FiberSpace m →L[ℂ] ℂ).smulRight (u i)

private lemma frameCLMOfVectors_apply {m : ℕ} (u : Fin m → H) (ξ : FiberSpace m) :
    frameCLMOfVectors u ξ = ∑ i : Fin m, ξ i • u i := by
  simp [frameCLMOfVectors]

private lemma contDiffAt_inner_complex {r : WithTop ℕ∞} {f g : E → H} {x : E}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ContDiffAt ℝ r (fun y ↦ inner ℂ (f y) (g y)) x := by
  let B : H →L[ℝ] H →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ inner ℂ u v
            map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
            map_smul' := fun c v ↦ by
              rw [show c • v = (c : ℂ) • v from (Complex.coe_smul c v).symm, inner_smul_right]
              rfl }
        map_add' := fun u₁ u₂ ↦ by ext v; simp [inner_add_left]
        map_smul' := fun c u ↦ by
          ext v
          change inner ℂ (c • u) v = (c : ℂ) * inner ℂ u v
          rw [show c • u = (c : ℂ) • u from (Complex.coe_smul c u).symm, inner_smul_left,
            Complex.conj_ofReal] }
      1 (fun u v ↦ by simpa [one_mul] using norm_inner_le_norm u v)
  have hB : ContDiff ℝ r (fun p : H × H ↦ B p.1 p.2) := B.isBoundedBilinearMap.contDiff
  exact hB.contDiffAt.comp x (hf.prodMk hg)

private lemma contDiffAt_complex_inv {r : WithTop ℕ∞} {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ r f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ r (fun y ↦ (f y)⁻¹) x := by
  have hinv : ContDiffAt ℝ r (Ring.inverse : ℂ → ℂ) (f x) := by
    have := contDiffAt_ringInverse (𝕜 := ℝ) (n := r) (Units.mk0 (f x) hne)
    simpa using this
  exact (hinv.comp x hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (congrFun Ring.inverse_eq_inv' (f y)).symm)

private lemma contDiffAt_gramSchmidt_complex {r : WithTop ℕ∞} {m : ℕ} {v : Fin m → E → H} {x : E}
    (hv : ∀ i, ContDiffAt ℝ r (v i) x) (hli : LinearIndependent ℂ (fun i ↦ v i x)) (j : Fin m) :
    ContDiffAt ℝ r (fun y ↦ gramSchmidt ℂ (fun i ↦ v i y) j) x := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hg (i : Fin m) (hi : i < j) := ih i hi
    have hc (i : Fin m) (hi : i < j) :
        ContDiffAt ℝ r (fun y ↦ inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (v j y) /
          inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (gramSchmidt ℂ (fun k ↦ v k y) i)) x := by
      have hmul := (contDiffAt_inner_complex (hg i hi) (hv j)).mul
        (contDiffAt_complex_inv (contDiffAt_inner_complex (hg i hi) (hg i hi))
          (inner_self_ne_zero.mpr (gramSchmidt_ne_zero i hli)))
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
    have hsum : ContDiffAt ℝ r
        (fun y ↦ v j y - ∑ i ∈ Finset.Iio j,
          (inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (v j y) /
            inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (gramSchmidt ℂ (fun k ↦ v k y) i)) •
            gramSchmidt ℂ (fun k ↦ v k y) i) x :=
      (hv j).sub (ContDiffAt.sum fun i hi ↦
        (hc i (Finset.mem_Iio.mp hi)).smul (hg i (Finset.mem_Iio.mp hi)))
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hdef := gramSchmidt_def'' ℂ (fun i ↦ v i y) j
    have hcoef : ∀ i ∈ Finset.Iio j,
        (inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (v j y) /
            inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (gramSchmidt ℂ (fun k ↦ v k y) i)) •
            gramSchmidt ℂ (fun k ↦ v k y) i =
          (inner ℂ (gramSchmidt ℂ (fun k ↦ v k y) i) (v j y) /
            (‖gramSchmidt ℂ (fun k ↦ v k y) i‖ : ℂ) ^ 2) •
            gramSchmidt ℂ (fun k ↦ v k y) i := by
      intro i _
      simp [inner_self_eq_norm_sq_to_K]
    rw [Finset.sum_congr rfl hcoef]
    exact eq_sub_of_add_eq hdef.symm

private lemma contDiffAt_gramSchmidtNormed_complex {r : WithTop ℕ∞} {m : ℕ} {v : Fin m → E → H}
    {x : E} (hv : ∀ i, ContDiffAt ℝ r (v i) x) (hli : LinearIndependent ℂ (fun i ↦ v i x))
    (j : Fin m) :
    ContDiffAt ℝ r (fun y ↦ gramSchmidtNormed ℂ (fun i ↦ v i y) j) x := by
  have hg := contDiffAt_gramSchmidt_complex hv hli j
  have hne : gramSchmidt ℂ (fun i ↦ v i x) j ≠ 0 := gramSchmidt_ne_zero j hli
  have hnorm_sq : ContDiffAt ℝ r (fun y ↦ ‖gramSchmidt ℂ (fun i ↦ v i y) j‖ ^ 2) x := by
    have hre : ContDiffAt ℝ r
        (fun y ↦ Complex.reCLM (inner ℂ (gramSchmidt ℂ (fun i ↦ v i y) j)
          (gramSchmidt ℂ (fun i ↦ v i y) j))) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_inner_complex hg hg)
    exact hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change ‖gramSchmidt ℂ (fun i ↦ v i y) j‖ ^ 2 =
        RCLike.re (inner ℂ (gramSchmidt ℂ (fun i ↦ v i y) j)
          (gramSchmidt ℂ (fun i ↦ v i y) j))
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)
  have hnorm : ContDiffAt ℝ r (fun y ↦ ‖gramSchmidt ℂ (fun i ↦ v i y) j‖) x := by
    have hsqrt : ContDiffAt ℝ r Real.sqrt (‖gramSchmidt ℂ (fun i ↦ v i x) j‖ ^ 2) :=
      Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    exact (hsqrt.comp x hnorm_sq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      (Real.sqrt_sq (norm_nonneg _)).symm)
  have hinv : ContDiffAt ℝ r (fun y ↦ (‖gramSchmidt ℂ (fun i ↦ v i y) j‖ : ℝ)⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hne)
  exact (hinv.smul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    change ((‖gramSchmidt ℂ (fun i ↦ v i y) j‖ : ℂ))⁻¹ • gramSchmidt ℂ (fun i ↦ v i y) j =
      (‖gramSchmidt ℂ (fun i ↦ v i y) j‖ : ℝ)⁻¹ • gramSchmidt ℂ (fun i ↦ v i y) j
    rw [← Complex.ofReal_inv, Complex.coe_smul])

variable [CompleteSpace H]

private lemma adjoint_frameCLMOfVectors_apply {m : ℕ} (u : Fin m → H) (w : H) (i : Fin m) :
    (frameCLMOfVectors u).adjoint w i = inner ℂ (u i) w := by
  have hinner : inner ℂ (EuclideanSpace.single i (1 : ℂ)) ((frameCLMOfVectors u).adjoint w) =
      inner ℂ (u i) w := by
    rw [ContinuousLinearMap.adjoint_inner_right, frameCLMOfVectors_apply]
    simp
  simpa [EuclideanSpace.inner_single_left] using hinner

private lemma frameCLMOfVectors_adjoint_comp_self {m : ℕ} {u : Fin m → H}
    (hu : Orthonormal ℂ u) :
    (frameCLMOfVectors u).adjoint ∘L frameCLMOfVectors u = 1 := by
  ext ξ i
  rw [ContinuousLinearMap.comp_apply, adjoint_frameCLMOfVectors_apply, frameCLMOfVectors_apply,
    inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp hu]

private lemma frameCLMOfVectors_self_comp_adjoint [FiniteDimensional ℂ H] {m : ℕ}
    {K : Submodule ℂ H} {u : Fin m → H} (hu : Orthonormal ℂ u)
    (hspan : Submodule.span ℂ (Set.range u) = K) :
    frameCLMOfVectors u ∘L (frameCLMOfVectors u).adjoint = K.starProjection := by
  ext w
  rw [ContinuousLinearMap.comp_apply, frameCLMOfVectors_apply]
  have hsum : (∑ i : Fin m, ((frameCLMOfVectors u).adjoint w i) • u i) =
      ∑ i : Fin m, inner ℂ (u i) w • u i :=
    Finset.sum_congr rfl (fun i _ ↦ by rw [adjoint_frameCLMOfVectors_apply])
  rw [hsum]
  have hdecomp : w = K.starProjection w + (w - K.starProjection w) := (add_sub_cancel _ _).symm
  have hmemK : K.starProjection w ∈ K := Submodule.starProjection_apply_mem K w
  have hortho : ∀ z ∈ K, inner ℂ z (w - K.starProjection w) = 0 := by
    intro z hz
    rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right K z w,
      Submodule.starProjection_eq_self_iff.mpr hz, sub_self]
  have hpart : ∀ i : Fin m, inner ℂ (u i) w = inner ℂ (u i) (K.starProjection w) := by
    intro i
    have hui : u i ∈ K := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, hortho (u i) hui, add_zero]
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hpart i])]
  have hrepr : ∀ z ∈ K, ∑ i : Fin m, inner ℂ (u i) z • u i = z := by
    intro z hz
    rw [← hspan] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      simp [orthonormal_iff_ite.mp hu]
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_right, add_smul, Finset.sum_add_distrib, hx, hy]
    · intro c x _ hx
      simp [inner_smul_right, mul_smul, ← Finset.smul_sum, hx]
  exact hrepr (K.starProjection w) hmemK

/-- Local `C^r` existence of orthonormal frames: around every point `x₀` of a `C^r` regular region
`U`, there is an open neighborhood `W ⊆ U` carrying a `C^r` local orthonormal frame for the
zero-mode projection `x ↦ (ker L x).starProjection`. -/
theorem LocalOrthonormalFrame.exists_smooth_frame [FiniteDimensional ℂ H] {L : E → H →L[ℂ] H}
    {U : Set E} {r : ℕ∞} {γ : ℝ} {m : ℕ}
    (hReg : IsRegularRegion L U (r : WithTop ℕ∞) γ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∃ Ψ : LocalOrthonormalFrame (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection) W m,
        ContDiffOn ℝ (r : WithTop ℕ∞) Ψ.frame W := by
  rcases (isRegularRegion_iff L U (r : WithTop ℕ∞) γ m).mp hReg with ⟨hopen, hL, hgap, hdim⟩
  let P₀ : E → H →L[ℂ] H := fun z ↦ (LinearMap.ker (L z).toLinearMap).starProjection
  have hP_cd : ContDiffOn ℝ (r : WithTop ℕ∞) P₀ U :=
    contDiffOn_starProjection_ker hopen hL hgap
  let b : Module.Basis (Fin m) ℂ (LinearMap.ker (L x₀).toLinearMap) :=
    Module.finBasisOfFinrankEq ℂ _ (hdim x₀ hx₀)
  let W : Set E := U ∩ {x : E | ‖P₀ x - P₀ x₀‖ < 1}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcontAt : ContinuousAt (fun z ↦ ‖P₀ z - P₀ x₀‖) x :=
      ((hP_cd.continuousOn.continuousAt (hopen.mem_nhds hx.1)).sub continuousAt_const).norm
    exact Filter.inter_mem (hopen.mem_nhds hx.1) (hcontAt.eventually (gt_mem_nhds hx.2))
  have hx₀W : x₀ ∈ W := ⟨hx₀, by simp⟩
  have hWU : W ⊆ U := Set.inter_subset_left
  let v : Fin m → E → H := fun i x ↦ P₀ x (b i : H)
  have hP_res : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ (P₀ z).restrictScalars ℝ) U :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ
      ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn hP_cd
  have hv_cd : ∀ i : Fin m, ContDiffOn ℝ (r : WithTop ℕ∞) (v i) W := fun i ↦
    ((ContinuousLinearMap.apply ℝ H (b i : H)).contDiff.comp_contDiffOn hP_res).mono hWU
  let u : Fin m → E → H := fun i x ↦ gramSchmidtNormed ℂ (fun j ↦ v j x) i
  let Ψ : LocalOrthonormalFrame P₀ W m :=
    { frame := fun x ↦ frameCLMOfVectors (fun i ↦ u i x)
      adjoint_comp_self := fun x hx ↦
        frameCLMOfVectors_adjoint_comp_self
          (gramSchmidtNormed_orthonormal (linearIndependent_starProjection_basis b hx.2))
      self_comp_adjoint := fun x hx ↦ by
        have hli := linearIndependent_starProjection_basis b hx.2
        have hsp := span_starProjection_basis_eq b (hdim x hx.1) hx.2
        have hspan : Submodule.span ℂ (Set.range fun i : Fin m ↦ u i x) =
            LinearMap.ker (L x).toLinearMap :=
          ((span_gramSchmidtNormed_range (fun j ↦ v j x)).trans
            (span_gramSchmidt ℂ (fun j ↦ v j x))).trans hsp
        exact frameCLMOfVectors_self_comp_adjoint (gramSchmidtNormed_orthonormal hli) hspan }
  refine ⟨W, hW_open, hx₀W, hWU, Ψ, ?_⟩
  intro x hx
  have hli : LinearIndependent ℂ (fun i ↦ v i x) := linearIndependent_starProjection_basis b hx.2
  have hu_cd : ∀ i : Fin m, ContDiffAt ℝ (r : WithTop ℕ∞) (u i) x := fun i ↦
    contDiffAt_gramSchmidtNormed_complex (fun j ↦ (hv_cd j).contDiffAt (hW_open.mem_nhds hx)) hli i
  have hsum_cd : ContDiffAt ℝ (r : WithTop ℕ∞)
      (fun y ↦ ∑ i : Fin m, (EuclideanSpace.proj i : FiberSpace m →L[ℂ] ℂ).smulRight (u i y)) x :=
    ContDiffAt.sum fun i _ ↦
      ((ContinuousLinearMap.smulRightL ℂ (FiberSpace m) H
        (EuclideanSpace.proj i : FiberSpace m →L[ℂ] ℂ)).restrictScalars ℝ).contDiff.contDiffAt.comp
        x (hu_cd i)
  exact hsum_cd.contDiffWithinAt

/-- The Berry connection `1`-form `A_x(v) = Ψ(x)* (dΨ_x(v))` associated with a local frame `Ψ`. -/
noncomputable def berryConnection {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x : E) (v : E) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  (Ψ x).adjoint ∘L fderiv ℝ Ψ x v

theorem berryConnection_def {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x v : E) :
    berryConnection Ψ x v = (Ψ x).adjoint ∘L fderiv ℝ Ψ x v := by rfl

/-- The Berry connection `1`-form packaged as a real continuous linear map
`E →L[ℝ] (ℂ^m →L[ℂ] ℂ^m)`. -/
noncomputable def berryConnectionCLM {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x : E) :
    E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m) :=
  let L : (FiberSpace m →L[ℂ] H) →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (Ψ x).adjoint ∘L T
        map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.comp_add _ _ _
        map_smul' := fun c T ↦ by ext ξ; simp }
      ‖(Ψ x).adjoint‖
      (fun T ↦ ContinuousLinearMap.opNorm_comp_le _ _)
  L.comp (fderiv ℝ Ψ x)

@[simp]
theorem berryConnectionCLM_apply {m : ℕ} (Ψ : E → FiberSpace m →L[ℂ] H) (x v : E) :
    berryConnectionCLM Ψ x v = berryConnection Ψ x v := by
  rfl

/-- Frame representation of the natural connection: for `s = Ψ ξ`,
`∇_v s = Ψ (dξ(v) + A(v) ξ)`. -/
theorem naturalConnection_frame_apply {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) {ξ : E → FiberSpace m} {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (hξ : DifferentiableAt ℝ ξ x) (v : E) :
    naturalConnection P (fun y ↦ Ψ.frame y (ξ y)) x v =
      Ψ.frame x (fderiv ℝ ξ x v + berryConnection Ψ.frame x v (ξ x)) := by
  let R : (FiberSpace m →L[ℂ] H) →L[ℝ] (FiberSpace m →L[ℝ] H) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (FiberSpace m) H ℝ ℝ).toContinuousLinearMap
  have hclm : HasFDerivAt (fun y ↦ (Ψ.frame y).restrictScalars ℝ)
      (R.comp (fderiv ℝ Ψ.frame x)) x :=
    R.hasFDerivAt.comp x hΨ.hasFDerivAt
  have hfd := hclm.clm_apply hξ.hasFDerivAt
  have hval : fderiv ℝ (fun y ↦ Ψ.frame y (ξ y)) x v =
      Ψ.frame x (fderiv ℝ ξ x v) + fderiv ℝ Ψ.frame x v (ξ x) := by
    have := congrArg (fun T : E →L[ℝ] H ↦ T v) hfd.fderiv
    simpa [R] using this
  rw [naturalConnection_apply, hval, ← Ψ.self_comp_adjoint x hx]
  simp only [ContinuousLinearMap.comp_apply, map_add]
  have h1 : (Ψ.frame x).adjoint (Ψ.frame x (fderiv ℝ ξ x v)) = fderiv ℝ ξ x v := by
    simpa using congrArg (fun T : FiberSpace m →L[ℂ] FiberSpace m ↦ T (fderiv ℝ ξ x v))
      (Ψ.adjoint_comp_self x hx)
  rw [h1]
  rfl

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

private lemma hasFDerivAt_clm_comp_complex {F G K : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K]
    [NormedSpace ℂ K] {f : E → G →L[ℂ] K} {g : E → F →L[ℂ] G} {f' : E →L[ℝ] (G →L[ℂ] K)}
    {g' : E →L[ℝ] (F →L[ℂ] G)} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ D : E →L[ℝ] (F →L[ℂ] K), HasFDerivAt (fun y ↦ f y ∘L g y) D x ∧
      ∀ v : E, D v = f' v ∘L g x + f x ∘L g' v := by
  let B : (G →L[ℂ] K) →L[ℝ] (F →L[ℂ] G) →L[ℝ] (F →L[ℂ] K) :=
    LinearMap.mkContinuous₂
      { toFun := fun S ↦
          { toFun := fun T ↦ S ∘L T
            map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.comp_add S T₁ T₂
            map_smul' := fun c T ↦ by ext ξ; simp }
        map_add' := fun S₁ S₂ ↦ by ext T ξ; simp
        map_smul' := fun c S ↦ by ext T ξ; simp }
      1 (fun S T ↦ by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le S T)
  have hcomp : HasFDerivAt (fun y ↦ f y ∘L g y)
      (B.isBoundedBilinearMap.deriv (f x, g x) ∘L f'.prod g') x := by
    simpa [Function.comp_def, B] using
      (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine ⟨B.isBoundedBilinearMap.deriv (f x, g x) ∘L f'.prod g', hcomp, fun v ↦ ?_⟩
  ext ξ
  simp [B, add_comm]

/-- Skew-adjointness of the Berry connection: `A(v)* = -A(v)` (i.e., `A` is `u(m)`-valued). -/
theorem berryConnection_adjoint_eq_neg {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (v : E) :
    (berryConnection Ψ.frame x v).adjoint = -(berryConnection Ψ.frame x v) := by
  have hadj : HasFDerivAt (fun y ↦ (Ψ.frame y).adjoint)
      ((adjointCLM (F := FiberSpace m) (G := H)) ∘L fderiv ℝ Ψ.frame x) x :=
    (adjointCLM (F := FiberSpace m) (G := H)).hasFDerivAt.comp x hΨ.hasFDerivAt
  obtain ⟨D, hprod, hD⟩ := hasFDerivAt_clm_comp_complex hadj hΨ.hasFDerivAt
  have hconst : HasFDerivAt (fun y ↦ (Ψ.frame y).adjoint ∘L Ψ.frame y)
      (0 : E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m)) x :=
    (hasFDerivAt_const (1 : FiberSpace m →L[ℂ] FiberSpace m) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy ↦ Ψ.adjoint_comp_self y hy))
  have hzero := congrArg (fun T : E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m) ↦ T v)
    (hprod.unique hconst)
  rw [hD v] at hzero
  have hsum : (fderiv ℝ Ψ.frame x v).adjoint ∘L Ψ.frame x +
      (Ψ.frame x).adjoint ∘L fderiv ℝ Ψ.frame x v = 0 := by
    simpa [adjointCLM] using hzero
  rw [berryConnection_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Gauge transformation law of the Berry connection under a unitary change of frame `Ψ' = Ψ g`:
`A' = g* A g + g* dg`. -/
theorem berryConnection_gaugeTransform {P : E → H →L[ℂ] H} {U : Set E} {m : ℕ}
    (Ψ : LocalOrthonormalFrame P U m) (g : E → FiberSpace m →L[ℂ] FiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (hg_diff : DifferentiableAt ℝ g x) (v : E) :
    berryConnection (Ψ.gaugeTransform g hg).frame x v =
      (g x).adjoint ∘L berryConnection Ψ.frame x v ∘L g x +
        (g x).adjoint ∘L fderiv ℝ g x v := by
  obtain ⟨D, hprod, hD⟩ := hasFDerivAt_clm_comp_complex hΨ.hasFDerivAt hg_diff.hasFDerivAt
  have hfd : fderiv ℝ (Ψ.gaugeTransform g hg).frame x v =
      fderiv ℝ Ψ.frame x v ∘L g x + Ψ.frame x ∘L fderiv ℝ g x v := by
    have hfun : (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y := rfl
    rw [hfun]
    have := congrArg (fun T : E →L[ℝ] (FiberSpace m →L[ℂ] H) ↦ T v) hprod.fderiv
    simpa [hD v] using this
  rw [berryConnection_def, berryConnection_def, LocalOrthonormalFrame.gaugeTransform_frame,
    hfd, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (Ψ.frame x).adjoint (Ψ.frame x),
    Ψ.adjoint_comp_self x hx,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]

end FrameExistenceAndBerry

end BerryConnection

/-! ## Real-Case (`o(m)` / `O(m)`) Berry Connection and General `GL(m, ℂ)` Gauge Transformation -/

section RealBerryConnection

/-- The canonical `m`-dimensional real Euclidean model space `ℝ^m`. -/
abbrev RealFiberSpace (m : ℕ) := EuclideanSpace ℝ (Fin m)

section RealFrameAlgebra

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real local orthonormal frame `Ψ : U → (ℝ^m →L[ℝ] H)` for a real projection family `P` on `U`,
satisfying `Ψ* Ψ = I_m` and `Ψ Ψ* = P`. -/
structure RealLocalOrthonormalFrame (P : E → H →L[ℝ] H) (U : Set E) (m : ℕ) where
  /-- The column-operator map `x ↦ Ψ(x) : ℝ^m →L[ℝ] H`. -/
  frame : E → RealFiberSpace m →L[ℝ] H
  /-- Orthonormality `Ψ(x)* Ψ(x) = I_m` on `U`. -/
  adjoint_comp_self : ∀ x ∈ U, (frame x).adjoint ∘L frame x = 1
  /-- Projection factorization `Ψ(x) Ψ(x)* = P(x)` on `U`. -/
  self_comp_adjoint : ∀ x ∈ U, frame x ∘L (frame x).adjoint = P x

namespace RealLocalOrthonormalFrame

variable {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}

/-- Every real projection admitting a local orthonormal frame is self-adjoint on `U`. -/
theorem isSelfAdjoint_proj (Ψ : RealLocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U) :
    IsSelfAdjoint (P x) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← Ψ.self_comp_adjoint x hx,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- The real projection acts as the identity on the frame: `P(x) Ψ(x) = Ψ(x)`. -/
theorem proj_comp_frame (Ψ : RealLocalOrthonormalFrame P U m) {x : E} (hx : x ∈ U) :
    P x ∘L Ψ.frame x = Ψ.frame x := by
  rw [← Ψ.self_comp_adjoint x hx, ContinuousLinearMap.comp_assoc, Ψ.adjoint_comp_self x hx,
    show (1 : RealFiberSpace m →L[ℝ] RealFiberSpace m) = ContinuousLinearMap.id ℝ _ from rfl,
    ContinuousLinearMap.comp_id]

/-- Orthogonal (`O(m)`) gauge transformation `Ψ'(x) = Ψ(x) g(x)` of a real orthonormal frame. -/
noncomputable def gaugeTransform (Ψ : RealLocalOrthonormalFrame P U m)
    (g : E → RealFiberSpace m →L[ℝ] RealFiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) :
    RealLocalOrthonormalFrame P U m where
  frame y := Ψ.frame y ∘L g y
  adjoint_comp_self y hy := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (Ψ.frame y).adjoint, Ψ.adjoint_comp_self y hy]
    change (g y).adjoint * (1 * g y) = 1; rw [one_mul]; exact (hg y hy).1
  self_comp_adjoint y hy := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (g y), (hg y hy).2,
      show (1 : RealFiberSpace m →L[ℝ] RealFiberSpace m) = ContinuousLinearMap.id ℝ _ from rfl,
      ContinuousLinearMap.id_comp, Ψ.self_comp_adjoint y hy]

@[simp]
theorem gaugeTransform_frame (Ψ : RealLocalOrthonormalFrame P U m)
    (g : E → RealFiberSpace m →L[ℝ] RealFiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) (y : E) :
    (Ψ.gaugeTransform g hg).frame y = Ψ.frame y ∘L g y := by rfl

end RealLocalOrthonormalFrame

end RealFrameAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section RealCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real natural projected connection `∇ s = P (ds)` for a real projection family `P`. -/
noncomputable def realNaturalConnection (P : E → H →L[ℝ] H) (s : E → H) (x : E) : E →L[ℝ] H :=
  P x ∘L fderiv ℝ s x

theorem realNaturalConnection_def (P : E → H →L[ℝ] H) (s : E → H) (x : E) :
    realNaturalConnection P s x = P x ∘L fderiv ℝ s x := by rfl

@[simp]
theorem realNaturalConnection_apply (P : E → H →L[ℝ] H) (s : E → H) (x v : E) :
    realNaturalConnection P s x v = P x (fderiv ℝ s x v) := by rfl

variable [CompleteSpace H]

/-- The real Berry connection `1`-form `A_x(v) = Ψ(x)* (dΨ_x(v))` for a real frame `Ψ`. -/
noncomputable def realBerryConnection {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v : E) :
    RealFiberSpace m →L[ℝ] RealFiberSpace m :=
  (Ψ x).adjoint ∘L fderiv ℝ Ψ x v

theorem realBerryConnection_def {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v : E) :
    realBerryConnection Ψ x v = (Ψ x).adjoint ∘L fderiv ℝ Ψ x v := by rfl

/-- The real Berry connection `1`-form packaged as `E →L[ℝ] (ℝ^m →L[ℝ] ℝ^m)`. -/
noncomputable def realBerryConnectionCLM {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x : E) :
    E →L[ℝ] (RealFiberSpace m →L[ℝ] RealFiberSpace m) :=
  (ContinuousLinearMap.compL ℝ (RealFiberSpace m) H (RealFiberSpace m) (Ψ x).adjoint).comp
    (fderiv ℝ Ψ x)

@[simp]
theorem realBerryConnectionCLM_apply {m : ℕ} (Ψ : E → RealFiberSpace m →L[ℝ] H) (x v : E) :
    realBerryConnectionCLM Ψ x v = realBerryConnection Ψ x v := by rfl

/-- Real-case frame representation of the natural connection: `∇_v (Ψ ξ) = Ψ (dξ(v) + A(v) ξ)`. -/
theorem realNaturalConnection_frame_apply {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) {ξ : E → RealFiberSpace m} {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (hξ : DifferentiableAt ℝ ξ x) (v : E) :
    realNaturalConnection P (fun y ↦ Ψ.frame y (ξ y)) x v =
      Ψ.frame x (fderiv ℝ ξ x v + realBerryConnection Ψ.frame x v (ξ x)) := by
  have hval : fderiv ℝ (fun y ↦ Ψ.frame y (ξ y)) x v =
      Ψ.frame x (fderiv ℝ ξ x v) + fderiv ℝ Ψ.frame x v (ξ x) := by
    simpa using congrArg (fun T : E →L[ℝ] H ↦ T v) (hΨ.hasFDerivAt.clm_apply hξ.hasFDerivAt).fderiv
  rw [realNaturalConnection_apply, hval, ← Ψ.self_comp_adjoint x hx]
  simp only [ContinuousLinearMap.comp_apply, map_add]
  have h1 : (Ψ.frame x).adjoint (Ψ.frame x (fderiv ℝ ξ x v)) = fderiv ℝ ξ x v := by
    simpa using congrArg (fun T : RealFiberSpace m →L[ℝ] RealFiberSpace m ↦ T (fderiv ℝ ξ x v))
      (Ψ.adjoint_comp_self x hx)
  rw [h1]; rfl

/-- Skew-adjointness of the real Berry connection: `A(v)* = -A(v)` (`o(m)`-valued `1`-form). -/
theorem realBerryConnection_adjoint_eq_neg {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (v : E) :
    (realBerryConnection Ψ.frame x v).adjoint = -realBerryConnection Ψ.frame x v := by
  let adjCLM : (RealFiberSpace m →L[ℝ] H) →L[ℝ] (H →L[ℝ] RealFiberSpace m) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.adjoint
        map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
        map_smul' := fun c T ↦ map_smul ContinuousLinearMap.adjoint c T }
      1 (fun T ↦ by
        change ‖T.adjoint‖ ≤ 1 * ‖T‖
        rw [one_mul, ContinuousLinearMap.adjoint.norm_map])
  have hprod := (adjCLM.hasFDerivAt.comp x hΨ.hasFDerivAt).clm_comp hΨ.hasFDerivAt
  have hconst : HasFDerivAt (fun y ↦ (Ψ.frame y).adjoint ∘L Ψ.frame y)
      (0 : E →L[ℝ] (RealFiberSpace m →L[ℝ] RealFiberSpace m)) x :=
    (hasFDerivAt_const (1 : RealFiberSpace m →L[ℝ] RealFiberSpace m) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy ↦ Ψ.adjoint_comp_self y hy))
  have hzero := congrArg (fun T : E →L[ℝ] (RealFiberSpace m →L[ℝ] RealFiberSpace m) ↦ T v)
    (hprod.unique hconst)
  have hsum : (Ψ.frame x).adjoint ∘L fderiv ℝ Ψ.frame x v +
      (fderiv ℝ Ψ.frame x v).adjoint ∘L Ψ.frame x = 0 := by
    simpa [adjCLM] using hzero
  rw [realBerryConnection_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Orthogonal (`O(m)`) gauge transformation law of the real Berry connection:
`A' = g* A g + g* dg`. -/
theorem realBerryConnection_gaugeTransform {P : E → H →L[ℝ] H} {U : Set E} {m : ℕ}
    (Ψ : RealLocalOrthonormalFrame P U m) (g : E → RealFiberSpace m →L[ℝ] RealFiberSpace m)
    (hg : ∀ y ∈ U, (g y).adjoint ∘L g y = 1 ∧ g y ∘L (g y).adjoint = 1) {x : E} (hx : x ∈ U)
    (hΨ : DifferentiableAt ℝ Ψ.frame x) (hg_diff : DifferentiableAt ℝ g x) (v : E) :
    realBerryConnection (Ψ.gaugeTransform g hg).frame x v =
      (g x).adjoint ∘L realBerryConnection Ψ.frame x v ∘L g x +
        (g x).adjoint ∘L fderiv ℝ g x v := by
  have hfd : fderiv ℝ (Ψ.gaugeTransform g hg).frame x v =
      fderiv ℝ Ψ.frame x v ∘L g x + Ψ.frame x ∘L fderiv ℝ g x v := by
    have hfun : (Ψ.gaugeTransform g hg).frame = fun y ↦ Ψ.frame y ∘L g y := rfl
    rw [hfun, (hΨ.hasFDerivAt.clm_comp hg_diff.hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  rw [realBerryConnection_def, realBerryConnection_def,
    RealLocalOrthonormalFrame.gaugeTransform_frame, hfd, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (Ψ.frame x).adjoint (Ψ.frame x), Ψ.adjoint_comp_self x hx,
    show (1 : RealFiberSpace m →L[ℝ] RealFiberSpace m) = ContinuousLinearMap.id ℝ _ from rfl,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]

end RealCase

/-- General `GL(m, ℂ)` gauge-transformed connection `1`-form `A' = g⁻¹ A g + g⁻¹ dg`
(Appendix A). -/
noncomputable def glGaugeTransformConnection {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m))
    (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m) (x v : E) :
    FiberSpace m →L[ℂ] FiberSpace m :=
  gInv x ∘L A x v ∘L g x + gInv x ∘L fderiv ℝ g x v

theorem glGaugeTransformConnection_def {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m))
    (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m) (x v : E) :
    glGaugeTransformConnection A g gInv x v =
      gInv x ∘L A x v ∘L g x + gInv x ∘L fderiv ℝ g x v := by rfl

/-- The `GL(m, ℂ)` gauge-transformed connection `1`-form packaged as `E →L[ℝ] (ℂ^m →L[ℂ] ℂ^m)`. -/
noncomputable def glGaugeTransformConnectionCLM {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m))
    (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m) (x : E) :
    E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m) :=
  let L := ((ContinuousLinearMap.compL ℂ (FiberSpace m) (FiberSpace m) (FiberSpace m))
    (gInv x)).restrictScalars ℝ
  let R := (((ContinuousLinearMap.compL ℂ (FiberSpace m) (FiberSpace m) (FiberSpace m)).flip)
    (g x)).restrictScalars ℝ
  (L.comp R).comp (A x) + L.comp (fderiv ℝ g x)

@[simp]
theorem glGaugeTransformConnectionCLM_apply {m : ℕ}
    (A : E → E →L[ℝ] (FiberSpace m →L[ℂ] FiberSpace m))
    (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m) (x v : E) :
    glGaugeTransformConnectionCLM A g gInv x v =
      glGaugeTransformConnection A g gInv x v := by rfl

/-- General `GL(m, ℂ)` gauge transformation of a frame connection `A = Ψ̃ dΨ` for a local frame
`Ψ` with dual left-inverse `Ψ̃` (`Ψ̃ Ψ = I_m`): changing `(Ψ, Ψ̃) ↦ (Ψ g, g⁻¹ Ψ̃)` yields
`A' = g⁻¹ A g + g⁻¹ dg` (Appendix A). -/
theorem berryConnection_gl_gaugeTransform {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} {U : Set E}
    (Ψ : E → FiberSpace m →L[ℂ] H) (ΨDual : E → H →L[ℂ] FiberSpace m)
    (hΨDual : ∀ y ∈ U, ΨDual y ∘L Ψ y = 1) (g gInv : E → FiberSpace m →L[ℂ] FiberSpace m)
    {x : E} (hx : x ∈ U) (hΨ : DifferentiableAt ℝ Ψ x) (hg : DifferentiableAt ℝ g x) (v : E) :
    (gInv x ∘L ΨDual x) ∘L fderiv ℝ (fun y ↦ Ψ y ∘L g y) x v =
      gInv x ∘L (ΨDual x ∘L fderiv ℝ Ψ x v) ∘L g x + gInv x ∘L fderiv ℝ g x v := by
  obtain ⟨D, hprod, hD⟩ := hasFDerivAt_clm_comp_complex hΨ.hasFDerivAt hg.hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ Ψ y ∘L g y) x v =
      fderiv ℝ Ψ x v ∘L g x + Ψ x ∘L fderiv ℝ g x v := by
    simpa [hD v] using congrArg (fun T : E →L[ℝ] (FiberSpace m →L[ℂ] H) ↦ T v) hprod.fderiv
  rw [hfd, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (ΨDual x) (Ψ x),
    hΨDual x hx,
    show (1 : FiberSpace m →L[ℂ] FiberSpace m) = ContinuousLinearMap.id ℂ _ from rfl,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]

end RealBerryConnection

end

end Papers.arxiv_2605_28326
