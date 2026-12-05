module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The Dilation Diffeomorphism of Spacetime and Differential Actions

Sections 2.1–2.3 of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered Compressible
Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module defines the 4-dimensional spacetime carrier `Spacetime = ℝ × Space3`, product open
spacetime domains `spacetimeDomain I Ω`, the spacetime dilation map
`spacetimeDilationMap L (t, x) = (L t, L x)` for `L > 0`, its `C^∞` diffeomorphism realizations
on arbitrary open domains `I × Ω → (LI) × (LΩ)` and on dilation-invariant domains, and its
Jacobian matrix `L • I_4`, determinant `L ^ 4`, tangent pushforward, and cotangent action.

## Main declarations

- `Space3`, `Spacetime`, `finrank_space3`, `finrank_spacetime`: 3D space and 4D spacetime carriers.
- `spacetimeDomain`, `dilatedTime`, `dilatedSpace`, `dilatedDomain`, `IsDilationInvariant`:
  open product spacetime domains and their dilated images.
- `spacetimeDilationMap`, `spacetimeDilation`, `spacetimeDilationSelf`,
  `spacetimeDilationAmbient`: spacetime dilation and its `C^∞` diffeomorphism realizations
  (Definition 2.1, Theorem 2.2).
- `fderiv_spacetimeDilationMap`, `det_fderiv_spacetimeDilationMap`, `dtVec`, `dxVec`,
  `mfderiv_spacetimeDilationAmbient_dtVec`, `mfderiv_spacetimeDilationAmbient_dxVec`,
  `mfderiv_spacetimeDilation_dtVec`, `mfderiv_spacetimeDilation_dxVec`,
  `cotangent_spacetimeDilationAmbient_snd`: Jacobian, tangent pushforward, and cotangent action
  (Proposition 2.3).

## Source correspondence

- `diffeomorphism_one.tex` (`\label{sec:dilation}`):
  - Definition 2.1: `spacetimeDilationMap`, `spacetimeDomain`, `dilatedDomain`.
  - Theorem 2.2 (`\label{thm:diffeo}`): `spacetimeDilation`, `spacetimeDilationSelf`,
    `spacetimeDilationAmbient`.
  - Proposition 2.3 (`\label{prop:jacobian}`): `fderiv_spacetimeDilationMap`,
    `det_fderiv_spacetimeDilationMap`, `dtVec`, `dxVec`, `mfderiv_spacetimeDilationAmbient_dtVec`,
    `mfderiv_spacetimeDilationAmbient_dxVec`, `mfderiv_spacetimeDilation_dtVec`,
    `mfderiv_spacetimeDilation_dxVec`, `cotangent_spacetimeDilationAmbient_snd`.

## Scope and conventions

- Definition 2.1 and Theorem 2.2 (`diffeomorphism_one.tex:245, 252`) write `\phi_L : M \to M` for
  arbitrary `M = I \times \Omega` and `L > 0`; `spacetimeDilation` refines the codomain to
  `dilatedDomain I Ω L = (LI) \times (L\Omega)` for general open `I, Ω`, and
  `spacetimeDilationSelf` provides the self-diffeomorphism under `IsDilationInvariant I Ω`.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_11566

/-! ### Spacetime Carriers and Open Domains -/

/-- Three-dimensional Euclidean spatial coordinates. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional spacetime `ℝ × Space3` with coordinates `(t, x₁, x₂, x₃)`. -/
abbrev Spacetime : Type := ℝ × Space3

/-- Spatial Euclidean space has real dimension `3`. -/
theorem finrank_space3 : Module.finrank ℝ Space3 = 3 := by
  simp [Space3]

/-- Spacetime has real dimension `4`. -/
theorem finrank_spacetime : Module.finrank ℝ Spacetime = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_space3]

/-- Open product spacetime domain `I × Ω ⊆ ℝ × Space3`. -/
def spacetimeDomain (I : Opens ℝ) (Ω : Opens Space3) : Opens Spacetime where
  carrier := (I : Set ℝ) ×ˢ (Ω : Set Space3)
  is_open' := I.isOpen.prod Ω.isOpen

/-- Defining characterization of `spacetimeDomain`. -/
theorem spacetimeDomain_def (I : Opens ℝ) (Ω : Opens Space3) :
    (spacetimeDomain I Ω : Set Spacetime) = (I : Set ℝ) ×ˢ (Ω : Set Space3) :=
  rfl

/-- Membership in `spacetimeDomain I Ω` splits into time and space membership. -/
@[simp]
theorem mem_spacetimeDomain {I : Opens ℝ} {Ω : Opens Space3} {p : Spacetime} :
    p ∈ spacetimeDomain I Ω ↔ p.1 ∈ I ∧ p.2 ∈ Ω :=
  Iff.rfl

/-- The product of the full time line and full space is the full spacetime. -/
@[simp]
theorem spacetimeDomain_top : spacetimeDomain ⊤ ⊤ = ⊤ := by
  ext p
  simp

/-- Dilated open time set `{L * t | t ∈ I}` for `L ≠ 0`, defined continuously as preimage under
`t ↦ L⁻¹ * t`. -/
def dilatedTime (I : Opens ℝ) (L : ℝ) : Opens ℝ where
  carrier := (fun t : ℝ ↦ L⁻¹ * t) ⁻¹' (I : Set ℝ)
  is_open' := I.isOpen.preimage (continuous_const_mul L⁻¹)

/-- Defining characterization of `dilatedTime`. -/
theorem dilatedTime_def (I : Opens ℝ) (L : ℝ) :
    (dilatedTime I L : Set ℝ) = (fun t : ℝ ↦ L⁻¹ * t) ⁻¹' (I : Set ℝ) :=
  rfl

/-- Membership characterization for `dilatedTime`. -/
@[simp]
theorem mem_dilatedTime {I : Opens ℝ} {L t : ℝ} :
    t ∈ dilatedTime I L ↔ L⁻¹ * t ∈ I :=
  Iff.rfl

/-- For `L ≠ 0`, `dilatedTime I L` equals the image of `I` under multiplication by `L`. -/
theorem coe_dilatedTime_of_ne_zero (I : Opens ℝ) {L : ℝ} (hL : L ≠ 0) :
    (dilatedTime I L : Set ℝ) = (fun t : ℝ ↦ L * t) '' (I : Set ℝ) := by
  ext t
  simp only [SetLike.mem_coe, mem_dilatedTime, mem_image]
  refine ⟨fun ht ↦ ⟨L⁻¹ * t, ht, mul_inv_cancel_left₀ hL t⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  simpa [inv_mul_cancel_left₀ hL s] using hs

/-- Dilation by `1` fixes any open time set. -/
@[simp]
theorem dilatedTime_one (I : Opens ℝ) : dilatedTime I 1 = I := by
  ext t
  simp

/-- Repeated dilation on time sets multiplies the scaling factors. -/
theorem dilatedTime_mul (I : Opens ℝ) (L₁ L₂ : ℝ) :
    dilatedTime (dilatedTime I L₂) L₁ = dilatedTime I (L₁ * L₂) := by
  ext t
  simp [mul_inv_rev, mul_assoc]

/-- Dilating by `L` and then by `L⁻¹` recovers the original open time set for `L ≠ 0`. -/
theorem dilatedTime_inv (I : Opens ℝ) {L : ℝ} (hL : L ≠ 0) :
    dilatedTime (dilatedTime I L) L⁻¹ = I := by
  ext t
  simp [inv_inv, inv_mul_cancel_left₀ hL]

/-- Dilation preserves the full real line. -/
@[simp]
theorem dilatedTime_top (L : ℝ) : dilatedTime ⊤ L = ⊤ := by
  ext t
  simp

/-- Dilated open spatial domain `{L • x | x ∈ Ω}` for `L ≠ 0`, defined continuously as preimage
under `x ↦ L⁻¹ • x`. -/
def dilatedSpace (Ω : Opens Space3) (L : ℝ) : Opens Space3 where
  carrier := (fun x : Space3 ↦ L⁻¹ • x) ⁻¹' (Ω : Set Space3)
  is_open' := Ω.isOpen.preimage (continuous_const_smul L⁻¹)

/-- Defining characterization of `dilatedSpace`. -/
theorem dilatedSpace_def (Ω : Opens Space3) (L : ℝ) :
    (dilatedSpace Ω L : Set Space3) = (fun x : Space3 ↦ L⁻¹ • x) ⁻¹' (Ω : Set Space3) :=
  rfl

/-- Membership characterization for `dilatedSpace`. -/
@[simp]
theorem mem_dilatedSpace {Ω : Opens Space3} {L : ℝ} {x : Space3} :
    x ∈ dilatedSpace Ω L ↔ L⁻¹ • x ∈ Ω :=
  Iff.rfl

/-- For `L ≠ 0`, `dilatedSpace Ω L` equals the image of `Ω` under scalar dilation by `L`. -/
theorem coe_dilatedSpace_of_ne_zero (Ω : Opens Space3) {L : ℝ} (hL : L ≠ 0) :
    (dilatedSpace Ω L : Set Space3) = (fun x : Space3 ↦ L • x) '' (Ω : Set Space3) := by
  ext x
  simp only [SetLike.mem_coe, mem_dilatedSpace, mem_image]
  refine ⟨fun hx ↦ ⟨L⁻¹ • x, hx, smul_inv_smul₀ hL x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa [inv_smul_smul₀ hL y] using hy

/-- Dilation by `1` fixes any open spatial domain. -/
@[simp]
theorem dilatedSpace_one (Ω : Opens Space3) : dilatedSpace Ω 1 = Ω := by
  ext x
  simp

/-- Repeated dilation on spatial domains multiplies the scaling factors. -/
theorem dilatedSpace_mul (Ω : Opens Space3) (L₁ L₂ : ℝ) :
    dilatedSpace (dilatedSpace Ω L₂) L₁ = dilatedSpace Ω (L₁ * L₂) := by
  ext x
  simp [mul_inv_rev, smul_smul]

/-- Dilating by `L` and then by `L⁻¹` recovers the original open spatial domain for `L ≠ 0`. -/
theorem dilatedSpace_inv (Ω : Opens Space3) {L : ℝ} (hL : L ≠ 0) :
    dilatedSpace (dilatedSpace Ω L) L⁻¹ = Ω := by
  ext x
  simp [inv_inv, inv_smul_smul₀ hL]

/-- Dilation preserves the full 3-dimensional space. -/
@[simp]
theorem dilatedSpace_top (L : ℝ) : dilatedSpace ⊤ L = ⊤ := by
  ext x
  simp

/-- Dilated open spacetime domain `(dilatedTime I L) ×ˢ (dilatedSpace Ω L)`, matching the image
`{L • p | p ∈ I ×ˢ Ω}` whenever `L ≠ 0`. -/
def dilatedDomain (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) : Opens Spacetime :=
  spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)

/-- Defining characterization of `dilatedDomain`. -/
theorem dilatedDomain_def (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    dilatedDomain I Ω L = spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L) :=
  rfl

/-- Membership characterization for `dilatedDomain`. -/
@[simp]
theorem mem_dilatedDomain {I : Opens ℝ} {Ω : Opens Space3} {L : ℝ} {p : Spacetime} :
    p ∈ dilatedDomain I Ω L ↔ L⁻¹ • p ∈ spacetimeDomain I Ω :=
  Iff.rfl

/-- For `L ≠ 0`, `dilatedDomain I Ω L` equals the image of `spacetimeDomain I Ω` under `L • ·`. -/
theorem coe_dilatedDomain_of_ne_zero (I : Opens ℝ) (Ω : Opens Space3) {L : ℝ} (hL : L ≠ 0) :
    (dilatedDomain I Ω L : Set Spacetime) =
      (fun p : Spacetime ↦ L • p) '' (spacetimeDomain I Ω : Set Spacetime) := by
  ext p
  simp only [SetLike.mem_coe, mem_dilatedDomain, mem_image]
  refine ⟨fun hp ↦ ⟨L⁻¹ • p, hp, smul_inv_smul₀ hL p⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  simpa [inv_smul_smul₀ hL q] using hq

/-- Dilation by `1` fixes `spacetimeDomain I Ω`. -/
@[simp]
theorem dilatedDomain_one (I : Opens ℝ) (Ω : Opens Space3) :
    dilatedDomain I Ω 1 = spacetimeDomain I Ω := by
  simp [dilatedDomain_def]

/-- Repeated dilation on spacetime domains multiplies the scaling factors. -/
theorem dilatedDomain_mul (I : Opens ℝ) (Ω : Opens Space3) (L₁ L₂ : ℝ) :
    dilatedDomain (dilatedTime I L₂) (dilatedSpace Ω L₂) L₁ = dilatedDomain I Ω (L₁ * L₂) := by
  simp [dilatedDomain_def, dilatedTime_mul, dilatedSpace_mul]

/-- Dilating by `L` and then by `L⁻¹` recovers `spacetimeDomain I Ω` for `L ≠ 0`. -/
theorem dilatedDomain_inv (I : Opens ℝ) (Ω : Opens Space3) {L : ℝ} (hL : L ≠ 0) :
    dilatedDomain (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ = spacetimeDomain I Ω := by
  simp [dilatedDomain_def, dilatedTime_inv I hL, dilatedSpace_inv Ω hL]

/-- Dilation preserves the full spacetime domain. -/
@[simp]
theorem dilatedDomain_top (L : ℝ) : dilatedDomain ⊤ ⊤ L = ⊤ := by
  simp [dilatedDomain_def]

/-- A product spacetime domain `I × Ω` is dilation-invariant if it is closed under positive
spacetime dilations `p ↦ L • p` for all `L > 0`. -/
def IsDilationInvariant (I : Opens ℝ) (Ω : Opens Space3) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ p ∈ spacetimeDomain I Ω, L • p ∈ spacetimeDomain I Ω

/-- Defining characterization of `IsDilationInvariant`. -/
theorem isDilationInvariant_def (I : Opens ℝ) (Ω : Opens Space3) :
    IsDilationInvariant I Ω ↔
      ∀ L : ℝ, 0 < L → ∀ p ∈ spacetimeDomain I Ω, L • p ∈ spacetimeDomain I Ω :=
  Iff.rfl

/-- Componentwise characterization of dilation invariance for nonempty `I` and `Ω`. -/
theorem isDilationInvariant_iff (I : Opens ℝ) (Ω : Opens Space3)
    (hI : (I : Set ℝ).Nonempty) (hΩ : (Ω : Set Space3).Nonempty) :
    IsDilationInvariant I Ω ↔
      (∀ L : ℝ, 0 < L → ∀ t ∈ I, L * t ∈ I) ∧
        (∀ L : ℝ, 0 < L → ∀ x ∈ Ω, L • x ∈ Ω) := by
  refine ⟨fun h ↦ ⟨fun L hL t ht ↦ ?_, fun L hL x hx ↦ ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hΩ
    exact (h L hL (t, x) ⟨ht, hx⟩).1
  · obtain ⟨t, ht⟩ := hI
    exact (h L hL (t, x) ⟨ht, hx⟩).2
  · rintro ⟨hI', hΩ'⟩ L hL p hp
    exact ⟨hI' L hL p.1 hp.1, hΩ' L hL p.2 hp.2⟩

/-- For a dilation-invariant domain `I × Ω` and `L > 0`, the dilated domain coincides with
`spacetimeDomain I Ω`. -/
theorem IsDilationInvariant.dilatedDomain_eq {I : Opens ℝ} {Ω : Opens Space3}
    (hInv : IsDilationInvariant I Ω) {L : ℝ} (hL : 0 < L) :
    dilatedDomain I Ω L = spacetimeDomain I Ω := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ hInv L⁻¹ (inv_pos.mpr hL) p hp⟩
  have h := hInv L hL (L⁻¹ • p) hp
  rwa [smul_inv_smul₀ hL.ne'] at h

/-- The full spacetime `ℝ × Space3` is dilation-invariant. -/
theorem isDilationInvariant_top : IsDilationInvariant ⊤ ⊤ := fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- The positive-time half-spacetime `(0, ∞) × Space3` is a non-trivial dilation-invariant
spacetime domain. -/
theorem isDilationInvariant_Ioi_top :
    IsDilationInvariant ⟨Set.Ioi 0, isOpen_Ioi⟩ ⊤ := by
  intro L hL p hp
  exact ⟨mul_pos hL hp.1, trivial⟩

/-! ### Definition 2.1 & Theorem 2.2: Dilation Map and Diffeomorphisms -/

/-- The spacetime dilation map `ϕ_L(t, x) = (L t, L x)` on `Spacetime`. -/
def spacetimeDilationMap (L : ℝ) (p : Spacetime) : Spacetime :=
  L • p

/-- Defining characterization of `spacetimeDilationMap`. -/
theorem spacetimeDilationMap_def (L : ℝ) (p : Spacetime) :
    spacetimeDilationMap L p = L • p :=
  rfl

/-- Evaluation of `spacetimeDilationMap`. -/
@[simp]
theorem spacetimeDilationMap_apply (L : ℝ) (p : Spacetime) :
    spacetimeDilationMap L p = L • p :=
  rfl

/-- Time coordinate of `spacetimeDilationMap`. -/
@[simp]
theorem spacetimeDilationMap_fst (L : ℝ) (p : Spacetime) :
    (spacetimeDilationMap L p).1 = L * p.1 :=
  rfl

/-- Spatial coordinate of `spacetimeDilationMap`. -/
@[simp]
theorem spacetimeDilationMap_snd (L : ℝ) (p : Spacetime) :
    (spacetimeDilationMap L p).2 = L • p.2 :=
  rfl

/-- Coordinate pair expression `ϕ_L(t, x) = (L t, L x)`. -/
theorem spacetimeDilationMap_eq_prod (L : ℝ) (p : Spacetime) :
    spacetimeDilationMap L p = (L * p.1, L • p.2) :=
  rfl

/-- `spacetimeDilationMap L` is smooth as a map between normed spaces. -/
theorem contDiff_spacetimeDilationMap_real (L : ℝ) :
    ContDiff ℝ ∞ (spacetimeDilationMap L) :=
  (L • ContinuousLinearMap.id ℝ Spacetime).contDiff

/-- `spacetimeDilationMap L` is smooth in the manifold sense on `Spacetime`. -/
theorem contDiff_spacetimeDilationMap (L : ℝ) :
    ContMDiff 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) ∞ (spacetimeDilationMap L) :=
  (contDiff_spacetimeDilationMap_real L).contMDiff

/-- For `L > 0`, spacetime dilation restricts to a `C^∞` diffeomorphism from `I × Ω` onto
`dilatedDomain I Ω L`, with inverse given by dilation by `L⁻¹`. -/
def spacetimeDilation (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    ↥(spacetimeDomain I Ω) ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ ↥(dilatedDomain I Ω L) where
  toFun p := ⟨spacetimeDilationMap L p.1, by
    simp [mem_dilatedDomain, spacetimeDilationMap_apply, inv_smul_smul₀ hL.ne']⟩
  invFun q := ⟨spacetimeDilationMap L⁻¹ q.1, q.2⟩
  left_inv p := Subtype.ext (inv_smul_smul₀ hL.ne' p.1)
  right_inv q := Subtype.ext (smul_inv_smul₀ hL.ne' q.1)
  contMDiff_toFun := ContMDiff.subtypeVal_comp_iff _ _ |>.mp
    ((contDiff_spacetimeDilationMap L).comp contMDiff_subtype_val)
  contMDiff_invFun := ContMDiff.subtypeVal_comp_iff _ _ |>.mp
    ((contDiff_spacetimeDilationMap L⁻¹).comp contMDiff_subtype_val)

/-- Forward action of `spacetimeDilation` on ambient coordinates. -/
@[simp]
theorem coe_spacetimeDilation_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (p : spacetimeDomain I Ω) :
    ((spacetimeDilation I Ω L hL p : dilatedDomain I Ω L) : Spacetime) =
      spacetimeDilationMap L p.1 :=
  rfl

/-- Inverse action of `spacetimeDilation` on ambient coordinates. -/
@[simp]
theorem coe_spacetimeDilation_symm_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (q : dilatedDomain I Ω L) :
    (((spacetimeDilation I Ω L hL).symm q : spacetimeDomain I Ω) : Spacetime) =
      spacetimeDilationMap L⁻¹ q.1 :=
  rfl

/-- The inverse of `spacetimeDilation I Ω L hL` acts identically to
`spacetimeDilation (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL)`. -/
theorem spacetimeDilation_symm_coe_eq (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (q : dilatedDomain I Ω L) :
    (((spacetimeDilation I Ω L hL).symm q : spacetimeDomain I Ω) : Spacetime) =
      (spacetimeDilation (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) q : Spacetime) :=
  rfl

/-- When `I × Ω` is dilation-invariant, `spacetimeDilationSelf` gives a `C^∞` self-diffeomorphism
of `spacetimeDomain I Ω` for every `L > 0`. -/
def spacetimeDilationSelf (I : Opens ℝ) (Ω : Opens Space3) (hInv : IsDilationInvariant I Ω)
    (L : ℝ) (hL : 0 < L) :
    ↥(spacetimeDomain I Ω) ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ ↥(spacetimeDomain I Ω) where
  toFun p := ⟨spacetimeDilationMap L p.1, hInv L hL p.1 p.2⟩
  invFun q := ⟨spacetimeDilationMap L⁻¹ q.1, hInv L⁻¹ (inv_pos.mpr hL) q.1 q.2⟩
  left_inv p := Subtype.ext (inv_smul_smul₀ hL.ne' p.1)
  right_inv q := Subtype.ext (smul_inv_smul₀ hL.ne' q.1)
  contMDiff_toFun := ContMDiff.subtypeVal_comp_iff _ _ |>.mp
    ((contDiff_spacetimeDilationMap L).comp contMDiff_subtype_val)
  contMDiff_invFun := ContMDiff.subtypeVal_comp_iff _ _ |>.mp
    ((contDiff_spacetimeDilationMap L⁻¹).comp contMDiff_subtype_val)

/-- Forward action of `spacetimeDilationSelf` on ambient coordinates. -/
@[simp]
theorem coe_spacetimeDilationSelf_apply (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) (L : ℝ) (hL : 0 < L) (p : spacetimeDomain I Ω) :
    ((spacetimeDilationSelf I Ω hInv L hL p : spacetimeDomain I Ω) : Spacetime) =
      spacetimeDilationMap L p.1 :=
  rfl

/-- The inverse of `spacetimeDilationSelf` for `L` is `spacetimeDilationSelf` for `L⁻¹`. -/
@[simp]
theorem spacetimeDilationSelf_symm (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) (L : ℝ) (hL : 0 < L) :
    (spacetimeDilationSelf I Ω hInv L hL).symm =
      spacetimeDilationSelf I Ω hInv L⁻¹ (inv_pos.mpr hL) :=
  Diffeomorph.ext fun _ ↦ Subtype.ext rfl

/-- Ambient spacetime dilation as a `C^∞` self-diffeomorphism of `Spacetime` for `L > 0`. -/
def spacetimeDilationAmbient (L : ℝ) (hL : 0 < L) :
    Spacetime ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ Spacetime where
  toFun := spacetimeDilationMap L
  invFun := spacetimeDilationMap L⁻¹
  left_inv p := inv_smul_smul₀ hL.ne' p
  right_inv q := smul_inv_smul₀ hL.ne' q
  contMDiff_toFun := contDiff_spacetimeDilationMap L
  contMDiff_invFun := contDiff_spacetimeDilationMap L⁻¹

/-- Coercion of `spacetimeDilationAmbient L hL` to a function is `spacetimeDilationMap L`. -/
@[simp]
theorem coe_spacetimeDilationAmbient (L : ℝ) (hL : 0 < L) :
    ⇑(spacetimeDilationAmbient L hL) = spacetimeDilationMap L :=
  rfl

/-- Pointwise evaluation of `spacetimeDilationAmbient`. -/
@[simp]
theorem spacetimeDilationAmbient_apply (L : ℝ) (hL : 0 < L) (p : Spacetime) :
    spacetimeDilationAmbient L hL p = spacetimeDilationMap L p :=
  rfl

/-! ### Proposition 2.3: Jacobian, Tangent Map, and Cotangent Action -/

/-- `spacetimeDilationMap L` has Fréchet derivative `L • id` at every point `p`. -/
theorem hasFDerivAt_spacetimeDilationMap (L : ℝ) (p : Spacetime) :
    HasFDerivAt (spacetimeDilationMap L) (L • ContinuousLinearMap.id ℝ Spacetime) p :=
  (L • ContinuousLinearMap.id ℝ Spacetime).hasFDerivAt

/-- The Fréchet derivative of `spacetimeDilationMap L` at `p` is `L • I_4`. -/
@[simp]
theorem fderiv_spacetimeDilationMap (L : ℝ) (p : Spacetime) :
    fderiv ℝ (spacetimeDilationMap L) p = L • ContinuousLinearMap.id ℝ Spacetime :=
  (hasFDerivAt_spacetimeDilationMap L p).fderiv

/-- Manifold differential of `spacetimeDilationMap L` acts by scaling by `L`. -/
theorem mfderiv_spacetimeDilationMap_apply (L : ℝ) (p : Spacetime)
    (v : TangentSpace 𝓘(ℝ, Spacetime) p) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p v = L • v := by
  rw [mfderiv_eq_fderiv, fderiv_spacetimeDilationMap]
  rfl

/-- The Jacobian determinant of `spacetimeDilationMap L` is `L ^ 4`. -/
theorem det_fderiv_spacetimeDilationMap (L : ℝ) (p : Spacetime) :
    (fderiv ℝ (spacetimeDilationMap L) p).toLinearMap.det = L ^ 4 := by
  rw [fderiv_spacetimeDilationMap, ContinuousLinearMap.toLinearMap_smul]
  change (L • (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime)).det = L ^ 4
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_spacetime]

/-- For `L > 0`, the Jacobian determinant of `spacetimeDilationMap L` is strictly positive. -/
theorem det_fderiv_spacetimeDilationMap_pos {L : ℝ} (hL : 0 < L) (p : Spacetime) :
    0 < (fderiv ℝ (spacetimeDilationMap L) p).toLinearMap.det := by
  rw [det_fderiv_spacetimeDilationMap]
  exact pow_pos hL 4

/-- Coordinate tangent vector `∂/∂t` on `Spacetime`. -/
def dtVec : Spacetime := (1, 0)

/-- Defining characterization of `dtVec`. -/
theorem dtVec_def : dtVec = (1, 0) :=
  rfl

@[simp]
theorem dtVec_fst : dtVec.1 = 1 :=
  rfl

@[simp]
theorem dtVec_snd : dtVec.2 = 0 :=
  rfl

/-- Coordinate spatial tangent vectors `∂/∂x_i` (`i ∈ Fin 3`) on `Spacetime`. -/
def dxVec (i : Fin 3) : Spacetime := (0, EuclideanSpace.single i 1)

/-- Defining characterization of `dxVec`. -/
theorem dxVec_def (i : Fin 3) : dxVec i = (0, EuclideanSpace.single i 1) :=
  rfl

@[simp]
theorem dxVec_fst (i : Fin 3) : (dxVec i).1 = 0 :=
  rfl

@[simp]
theorem dxVec_snd (i : Fin 3) : (dxVec i).2 = EuclideanSpace.single i 1 :=
  rfl

/-- The tangent pushforward of `spacetimeDilationAmbient L hL` scales any tangent vector by `L`. -/
theorem mfderiv_spacetimeDilationAmbient_apply (L : ℝ) (hL : 0 < L) (p : Spacetime)
    (v : TangentSpace 𝓘(ℝ, Spacetime) p) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationAmbient L hL) p v = L • v :=
  mfderiv_spacetimeDilationMap_apply L p v

/-- The tangent pushforward of `spacetimeDilationAmbient` sends `∂/∂t` to `L • ∂/∂t`. -/
theorem mfderiv_spacetimeDilationAmbient_dtVec (L : ℝ) (hL : 0 < L) (p : Spacetime) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationAmbient L hL) p dtVec = L • dtVec :=
  mfderiv_spacetimeDilationAmbient_apply L hL p dtVec

/-- The tangent pushforward of `spacetimeDilationAmbient` sends `∂/∂x_i` to `L • ∂/∂x_i`. -/
theorem mfderiv_spacetimeDilationAmbient_dxVec (L : ℝ) (hL : 0 < L) (p : Spacetime) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationAmbient L hL) p (dxVec i) =
      L • dxVec i :=
  mfderiv_spacetimeDilationAmbient_apply L hL p (dxVec i)

/-- The inverse tangent pushforward sends `∂/∂t` to `L⁻¹ • ∂/∂t`. -/
theorem mfderiv_spacetimeDilationAmbient_symm_dtVec (L : ℝ) (hL : 0 < L) (p : Spacetime) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationAmbient L hL).symm p dtVec =
      L⁻¹ • dtVec :=
  mfderiv_spacetimeDilationMap_apply L⁻¹ p dtVec

/-- The inverse tangent pushforward sends `∂/∂x_i` to `L⁻¹ • ∂/∂x_i`. -/
theorem mfderiv_spacetimeDilationAmbient_symm_dxVec (L : ℝ) (hL : 0 < L) (p : Spacetime)
    (i : Fin 3) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationAmbient L hL).symm p (dxVec i) =
      L⁻¹ • dxVec i :=
  mfderiv_spacetimeDilationMap_apply L⁻¹ p (dxVec i)

/-- On an open domain `I × Ω`, the tangent pushforward of `spacetimeDilation` scales tangent vectors
by `L`. -/
theorem mfderiv_spacetimeDilation_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (p : spacetimeDomain I Ω) (v : TangentSpace 𝓘(ℝ, Spacetime) p) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL) p v = L • v := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (f := spacetimeDilation I Ω L hL) (x := p) v]
  change mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime)
    (spacetimeDilationMap L ∘ Subtype.val) p v = L • v
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := spacetimeDilationMap L) (x := p) v]
  exact mfderiv_spacetimeDilationMap_apply L p.1 v

/-- On `spacetimeDomain I Ω`, the tangent pushforward of `spacetimeDilation` sends `∂/∂t` to
`L • ∂/∂t`. -/
theorem mfderiv_spacetimeDilation_dtVec (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (p : spacetimeDomain I Ω) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL) p dtVec = L • dtVec :=
  mfderiv_spacetimeDilation_apply I Ω L hL p dtVec

/-- On `spacetimeDomain I Ω`, the tangent pushforward of `spacetimeDilation` sends `∂/∂x_i` to
`L • ∂/∂x_i`. -/
theorem mfderiv_spacetimeDilation_dxVec (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (p : spacetimeDomain I Ω) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL) p (dxVec i) =
      L • dxVec i :=
  mfderiv_spacetimeDilation_apply I Ω L hL p (dxVec i)

/-- On `dilatedDomain I Ω L`, the inverse tangent pushforward scales tangent vectors by `L⁻¹`. -/
theorem mfderiv_spacetimeDilation_symm_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (q : dilatedDomain I Ω L) (v : TangentSpace 𝓘(ℝ, Spacetime) q) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL).symm q v = L⁻¹ • v := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (f := (spacetimeDilation I Ω L hL).symm) (x := q) v]
  change mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime)
    (spacetimeDilationMap L⁻¹ ∘ Subtype.val) q v = L⁻¹ • v
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := spacetimeDilationMap L⁻¹) (x := q) v]
  exact mfderiv_spacetimeDilationMap_apply L⁻¹ q.1 v

/-- On `dilatedDomain I Ω L`, the inverse tangent pushforward sends `∂/∂t` to `L⁻¹ • ∂/∂t`. -/
theorem mfderiv_spacetimeDilation_symm_dtVec (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (q : dilatedDomain I Ω L) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL).symm q dtVec =
      L⁻¹ • dtVec :=
  mfderiv_spacetimeDilation_symm_apply I Ω L hL q dtVec

/-- On `dilatedDomain I Ω L`, the inverse tangent pushforward sends `∂/∂x_i` to `L⁻¹ • ∂/∂x_i`. -/
theorem mfderiv_spacetimeDilation_symm_dxVec (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (q : dilatedDomain I Ω L) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilation I Ω L hL).symm q (dxVec i) =
      L⁻¹ • dxVec i :=
  mfderiv_spacetimeDilation_symm_apply I Ω L hL q (dxVec i)

/-- The cotangent lift of `spacetimeDilationAmbient L hL` scales covectors by `L⁻¹`. -/
theorem cotangent_spacetimeDilationAmbient_snd (L : ℝ) (hL : 0 < L)
    (z : TauCeti.CotangentBundle 𝓘(ℝ, Spacetime) Spacetime)
    (w : TangentSpace 𝓘(ℝ, Spacetime) ((spacetimeDilationAmbient L hL) z.proj)) :
    (((spacetimeDilationAmbient L hL).cotangent z).2 : Spacetime →L[ℝ] ℝ) w =
      L⁻¹ * (z.2 : Spacetime →L[ℝ] ℝ) w := by
  rw [Diffeomorph.cotangent_snd_apply]
  change z.2 (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L⁻¹)
    ((spacetimeDilationAmbient L hL) z.proj) w) = L⁻¹ * z.2 w
  rw [mfderiv_spacetimeDilationMap_apply]
  let v : TangentSpace 𝓘(ℝ, Spacetime) z.proj := w
  change z.2 (L⁻¹ • v) = L⁻¹ * z.2 v
  rw [map_smul, smul_eq_mul]

end Papers.arxiv_2609_11566
