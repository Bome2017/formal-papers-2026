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

public import Papers.arxiv_2609_11566.SpacetimeDilation
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Spacetime Differential Forms, Volume Form, One-Parameter Group, and Flow

Section 2 of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered Compressible
Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module formalizes the coordinate 1-forms `dt`, `dx_i` and their pullback laws, the standard
spacetime volume 4-form `μ = dt ∧ dx₁ ∧ dx₂ ∧ dx₃` and orientation preservation (`ϕ_L^* μ = L^4 μ`),
the smooth one-parameter group homomorphism `spacetimeDilationHom : ℝ_{>0} →* Diff(M)`, and the
infinitesimal generator `X_dil = t ∂/∂t + x_i ∂/∂x_i` with its global exponential flow `ϕ_{exp s}`.

## Main declarations

- `dtForm`, `dxForm`, `dtFormOn`, `dxFormOn`, `mpullback_dtForm`, `mpullback_dxForm`,
  `mpullback_spacetimeDilation_dtFormOn`, `mpullback_spacetimeDilation_dxFormOn`: coordinate
  1-forms and their pullback laws (Proposition 2.3).
- `spacetimeVolumeForm`, `spacetimeVolumeForm_eq_wedge`, `mpullback_spacetimeVolumeForm`,
  `spacetimeVolumeForm_orientation_preserving`, `spacetimeVolumeFormOn`: standard spacetime
  volume form `dt ∧ dx₁ ∧ dx₂ ∧ dx₃` and orientation preservation (Corollary 2.4).
- `spacetimeDilationHom`, `spacetimeDilationSelfHom`, `contDiff_spacetimeDilation_joint`,
  `contMDiff_spacetimeDilation_joint`: one-parameter group structure and joint smoothness
  (Theorem 2.5).
- `dilationGenerator`, `dilationFlow`, `isMIntegralCurve_dilationFlow`,
  `isCompleteVectorField_dilationGenerator`, `dilationFlow_eq_flowOf`: infinitesimal generator
  and exponential flow (Proposition 2.6).

## Source correspondence

- `diffeomorphism_one.tex` (`\label{sec:dilation}`):
  - Proposition 2.3 (`\label{prop:jacobian}`): `dtForm`, `dxForm`, `mpullback_dtForm`,
    `mpullback_dxForm`, `mpullback_spacetimeDilation_dtFormOn`,
    `mpullback_spacetimeDilation_dxFormOn`.
  - Corollary 2.4: `spacetimeVolumeForm`, `spacetimeVolumeForm_eq_wedge`,
    `mpullback_spacetimeVolumeForm`, `spacetimeVolumeForm_orientation_preserving`.
  - Theorem 2.5 (`\label{thm:group}`): `spacetimeDilationHom`, `spacetimeDilationSelfHom`,
    `contDiff_spacetimeDilation_joint`, `contMDiff_spacetimeDilation_joint`.
  - Proposition 2.6: `dilationGenerator`, `dilationGenerator_eq_sum`,
    `hasDerivAt_spacetimeDilationMap_one`, `dilationFlow`, `dilationFlow_eq_flowOf`.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_11566

/-! ### Proposition 2.3: Coordinate 1-Forms and Pullback Action -/

/-- The coordinate 1-form `dt` on `Spacetime`. -/
def dtForm : SmoothForm 𝓘(ℝ, Spacetime) Spacetime ℝ 1 :=
  TauCeti.SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ Spacetime ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ Space3))

/-- The coordinate 1-forms `dx_i` (`i ∈ Fin 3`) on `Spacetime`. -/
def dxForm (i : Fin 3) : SmoothForm 𝓘(ℝ, Spacetime) Spacetime ℝ 1 :=
  TauCeti.SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ Spacetime ℝ (0 : Fin 1)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space3)))

/-- Evaluation of `dtForm` on a tangent vector extracts its time component. -/
@[simp]
theorem dtForm_apply (p : Spacetime) (v : Fin 1 → TangentSpace 𝓘(ℝ, Spacetime) p) :
    dtForm.1 p v = (NormedSpace.fromTangentSpace p (v 0)).1 := by
  rw [dtForm, TauCeti.SmoothForm.const_apply]
  rfl

/-- Evaluation of `dxForm i` on a tangent vector extracts its `i`-th spatial component. -/
@[simp]
theorem dxForm_apply (i : Fin 3) (p : Spacetime) (v : Fin 1 → TangentSpace 𝓘(ℝ, Spacetime) p) :
    (dxForm i).1 p v = (NormedSpace.fromTangentSpace p (v 0)).2 i := by
  rw [dxForm, TauCeti.SmoothForm.const_apply]
  rfl

/-- Pairing `dt` with `∂/∂t` gives `1`. -/
theorem dtForm_dtVec (p : Spacetime) :
    dtForm.1 p ![(NormedSpace.fromTangentSpace p).symm dtVec] = 1 := by
  simp [ContinuousLinearEquiv.apply_symm_apply]

/-- Pairing `dt` with `∂/∂x_i` gives `0`. -/
theorem dtForm_dxVec (p : Spacetime) (i : Fin 3) :
    dtForm.1 p ![(NormedSpace.fromTangentSpace p).symm (dxVec i)] = 0 := by
  simp [ContinuousLinearEquiv.apply_symm_apply]

/-- Pairing `dx_i` with `∂/∂t` gives `0`. -/
theorem dxForm_dtVec (i : Fin 3) (p : Spacetime) :
    (dxForm i).1 p ![(NormedSpace.fromTangentSpace p).symm dtVec] = 0 := by
  simp [ContinuousLinearEquiv.apply_symm_apply]

/-- Pairing `dx_i` with `∂/∂x_j` gives the Kronecker delta `δ_{ij}`. -/
theorem dxForm_dxVec (i j : Fin 3) (p : Spacetime) :
    (dxForm i).1 p ![(NormedSpace.fromTangentSpace p).symm (dxVec j)] =
      if i = j then 1 else 0 := by
  simp [ContinuousLinearEquiv.apply_symm_apply, PiLp.single_apply]

/-- Pullback of `dt` along `spacetimeDilationMap L` is `L • dt`. -/
@[simp]
theorem mpullback_dtForm (L : ℝ) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationMap L) (contDiff_spacetimeDilationMap L)
        dtForm =
      L • dtForm := by
  ext p v
  rw [TauCeti.SmoothForm.mpullback_apply, dtForm_apply]
  change (NormedSpace.fromTangentSpace (spacetimeDilationMap L p)
    (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v 0))).1 =
    L * dtForm.1 p v
  rw [dtForm_apply]
  change (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v 0)).1 =
    L * (v 0).1
  rw [mfderiv_spacetimeDilationMap_apply]
  rfl

/-- Pullback of `dx_i` along `spacetimeDilationMap L` is `L • dx_i`. -/
@[simp]
theorem mpullback_dxForm (L : ℝ) (i : Fin 3) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationMap L) (contDiff_spacetimeDilationMap L)
        (dxForm i) =
      L • dxForm i := by
  ext p v
  rw [TauCeti.SmoothForm.mpullback_apply, dxForm_apply]
  change (NormedSpace.fromTangentSpace (spacetimeDilationMap L p)
    (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v 0))).2 i =
    L * (dxForm i).1 p v
  rw [dxForm_apply]
  change (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v 0)).2 i =
    L * (v 0).2 i
  rw [mfderiv_spacetimeDilationMap_apply]
  rfl

/-- Pullback of `dt` along `spacetimeDilationAmbient L hL` is `L • dt`. -/
theorem mpullback_spacetimeDilationAmbient_dtForm (L : ℝ) (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL)
        (spacetimeDilationAmbient L hL).contMDiff dtForm =
      L • dtForm :=
  mpullback_dtForm L

/-- Pullback of `dx_i` along `spacetimeDilationAmbient L hL` is `L • dx_i`. -/
theorem mpullback_spacetimeDilationAmbient_dxForm (L : ℝ) (hL : 0 < L) (i : Fin 3) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL)
        (spacetimeDilationAmbient L hL).contMDiff (dxForm i) =
      L • dxForm i :=
  mpullback_dxForm L i

/-- Pullback of `dt` along the inverse diffeomorphism `(spacetimeDilationAmbient L hL).symm` is
`L⁻¹ • dt`. -/
theorem mpullback_spacetimeDilationAmbient_symm_dtForm (L : ℝ) (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL).symm
        (spacetimeDilationAmbient L hL).symm.contMDiff dtForm =
      L⁻¹ • dtForm :=
  mpullback_dtForm L⁻¹

/-- Pullback of `dx_i` along the inverse diffeomorphism `(spacetimeDilationAmbient L hL).symm` is
`L⁻¹ • dx_i`. -/
theorem mpullback_spacetimeDilationAmbient_symm_dxForm (L : ℝ) (hL : 0 < L) (i : Fin 3) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL).symm
        (spacetimeDilationAmbient L hL).symm.contMDiff (dxForm i) =
      L⁻¹ • dxForm i :=
  mpullback_dxForm L⁻¹ i

/-- Restriction of `dt` to an open spacetime domain `U`. -/
def dtFormOn (U : Opens Spacetime) : SmoothForm 𝓘(ℝ, Spacetime) U ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → Spacetime) contMDiff_subtype_val dtForm

/-- Restriction of `dx_i` to an open spacetime domain `U`. -/
def dxFormOn (U : Opens Spacetime) (i : Fin 3) : SmoothForm 𝓘(ℝ, Spacetime) U ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → Spacetime) contMDiff_subtype_val (dxForm i)

/-- Pullback of `dt` along `spacetimeDilation I Ω L hL` multiplies by `L`. -/
theorem mpullback_spacetimeDilation_dtFormOn (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilation I Ω L hL)
        (spacetimeDilation I Ω L hL).contMDiff (dtFormOn (dilatedDomain I Ω L)) =
      L • dtFormOn (spacetimeDomain I Ω) := by
  rw [dtFormOn, TauCeti.SmoothForm.mpullback_mpullback]
  have heq : TauCeti.SmoothForm.mpullback
      ((Subtype.val : ↥(dilatedDomain I Ω L) → Spacetime) ∘ spacetimeDilation I Ω L hL)
      (contMDiff_subtype_val.comp (spacetimeDilation I Ω L hL).contMDiff) dtForm =
      TauCeti.SmoothForm.mpullback
        (spacetimeDilationMap L ∘ (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime))
        ((contDiff_spacetimeDilationMap L).comp contMDiff_subtype_val) dtForm := rfl
  rw [heq, ← TauCeti.SmoothForm.mpullback_mpullback
      (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime) (spacetimeDilationMap L)
      contMDiff_subtype_val (contDiff_spacetimeDilationMap L) dtForm,
    mpullback_dtForm, map_smul]
  rfl

/-- Pullback of `dx_i` along `spacetimeDilation I Ω L hL` multiplies by `L`. -/
theorem mpullback_spacetimeDilation_dxFormOn (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (i : Fin 3) :
    TauCeti.SmoothForm.mpullback (spacetimeDilation I Ω L hL)
        (spacetimeDilation I Ω L hL).contMDiff (dxFormOn (dilatedDomain I Ω L) i) =
      L • dxFormOn (spacetimeDomain I Ω) i := by
  rw [dxFormOn, TauCeti.SmoothForm.mpullback_mpullback]
  have heq : TauCeti.SmoothForm.mpullback
      ((Subtype.val : ↥(dilatedDomain I Ω L) → Spacetime) ∘ spacetimeDilation I Ω L hL)
      (contMDiff_subtype_val.comp (spacetimeDilation I Ω L hL).contMDiff) (dxForm i) =
      TauCeti.SmoothForm.mpullback
        (spacetimeDilationMap L ∘ (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime))
        ((contDiff_spacetimeDilationMap L).comp contMDiff_subtype_val) (dxForm i) := rfl
  rw [heq, ← TauCeti.SmoothForm.mpullback_mpullback
      (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime) (spacetimeDilationMap L)
      contMDiff_subtype_val (contDiff_spacetimeDilationMap L) (dxForm i),
    mpullback_dxForm, map_smul]
  rfl

/-! ### Corollary 2.4: Standard Volume Form and Orientation Preservation -/

/-- Canonical linear homeomorphism identifying `Spacetime` with `Fin 4 → ℝ`. -/
def spacetimeCoordEquiv : Spacetime ≃L[ℝ] (Fin 4 → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, WithLp.toLp 2 (Fin.tail u))
  left_inv p := Prod.ext rfl (by ext i; rfl)
  right_inv u := Fin.cons_self_tail u
  map_add' p q := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  map_smul' c p := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply i.succ))

/-- Standard coordinate basis `(∂/∂t, ∂/∂x₁, ∂/∂x₂, ∂/∂x₃)` of `Spacetime`. -/
def spacetimeBasis : Module.Basis (Fin 4) ℝ Spacetime :=
  Module.Basis.ofEquivFun spacetimeCoordEquiv.toLinearEquiv

private theorem spacetimeBasis_eq_vec :
    (⇑spacetimeBasis : Fin 4 → Spacetime) = ![dtVec, dxVec 0, dxVec 1, dxVec 2] := by
  rw [spacetimeBasis, Module.Basis.coe_ofEquivFun]
  funext i
  fin_cases i
  · apply Prod.ext
    · simp [spacetimeCoordEquiv, dtVec_fst]
    · apply PiLp.ext; intro j; fin_cases j <;> simp [spacetimeCoordEquiv, dtVec_snd, Fin.tail]
  · apply Prod.ext
    · simp [spacetimeCoordEquiv, dxVec_fst]
    · apply PiLp.ext; intro j; fin_cases j <;> simp [spacetimeCoordEquiv, dxVec_snd, Fin.tail]
  · apply Prod.ext
    · simp [spacetimeCoordEquiv, dxVec_fst]
    · apply PiLp.ext; intro j; fin_cases j <;> simp [spacetimeCoordEquiv, dxVec_snd, Fin.tail]
  · apply Prod.ext
    · simp [spacetimeCoordEquiv, dxVec_fst]
    · apply PiLp.ext; intro j; fin_cases j <;> simp [spacetimeCoordEquiv, dxVec_snd, Fin.tail]

/-- Helper for evaluating `1`-form wedge `φ ∧ ψ` on `(v₀, v₁, ..., v_l)` when `φ` vanishes on
`v₁, ..., v_l`. -/
private theorem wedge_one_apply_of_tail_zero {l : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Spacetime) Spacetime ℝ 1)
    (ψ : SmoothForm 𝓘(ℝ, Spacetime) Spacetime ℝ l)
    (p : Spacetime) (v : Fin (1 + l) → TangentSpace 𝓘(ℝ, Spacetime) p)
    (hzero : ∀ j : Fin l, φ.1 p ![v (Fin.natAdd 1 j)] = 0) :
    (TauCeti.SmoothForm.wedge φ ψ).1 p v =
      φ.1 p ![v (Fin.castAdd l 0)] * ψ.1 p (fun j ↦ v (Fin.natAdd 1 j)) := by
  cases l with
  | zero =>
    rw [TauCeti.SmoothForm.wedge_apply_zero_right]
    congr 1
    · congr 1; funext i; fin_cases i; rfl
    · congr 1; exact Subsingleton.elim _ _
  | succ m =>
    have hcast : ∀ σ : Equiv.Perm (Fin (1 + (m + 1))),
        (fun i : Fin 1 ↦ v (σ (Fin.castAdd (m + 1) i))) =
          ![v (σ (Fin.castAdd (m + 1) 0))] := fun σ ↦ by
      funext i; fin_cases i; rfl
    rw [TauCeti.SmoothForm.wedge_apply]
    have hsum_cong :
        (∑ σ : Equiv.Perm (Fin (1 + (m + 1))), Equiv.Perm.sign σ •
          (φ.1 p (fun i ↦ v (σ (Fin.castAdd (m + 1) i))) *
            ψ.1 p (fun j ↦ v (σ (Fin.natAdd 1 j))))) =
        ∑ σ : Equiv.Perm (Fin (1 + (m + 1))), Equiv.Perm.sign σ •
          (φ.1 p ![v (σ (Fin.castAdd (m + 1) 0))] *
            ψ.1 p (fun j ↦ v (σ (Fin.natAdd 1 j)))) :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [hcast σ]
    rw [hsum_cong]
    let e : Fin (1 + (m + 1)) ≃ Fin (m + 2) := finCongr (Nat.add_comm 1 (m + 1))
    let pe : Equiv.Perm (Fin (1 + (m + 1))) ≃ Equiv.Perm (Fin (m + 2)) := Equiv.permCongr e
    have he_0 : ∀ σ : Equiv.Perm (Fin (1 + (m + 1))),
        e (σ (Fin.castAdd (m + 1) 0)) = pe σ 0 := fun σ ↦ by
      simp only [pe, Equiv.permCongr_apply]
      congr 2
    have he_succ : ∀ (σ : Equiv.Perm (Fin (1 + (m + 1)))) (j : Fin (m + 1)),
        e (σ (Fin.natAdd 1 j)) = pe σ j.succ := fun σ j ↦ by
      simp only [pe, Equiv.permCongr_apply]
      congr 2
      ext
      simp [e, Nat.add_comm]
    have heq :
        (∑ σ : Equiv.Perm (Fin (1 + (m + 1))), Equiv.Perm.sign σ •
          (φ.1 p ![v (σ (Fin.castAdd (m + 1) 0))] *
            ψ.1 p (fun j ↦ v (σ (Fin.natAdd 1 j))))) =
        ∑ τ : Equiv.Perm (Fin (m + 2)), Equiv.Perm.sign τ •
          (φ.1 p ![v (e.symm (τ 0))] * ψ.1 p (fun j ↦ v (e.symm (τ j.succ)))) := by
      refine Fintype.sum_equiv pe _ _ fun σ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      have harg1 : (![v (σ (Fin.castAdd (m + 1) 0))] : Fin 1 → _) =
          ![v (e.symm ((pe σ) 0))] := by
        rw [← he_0, Equiv.symm_apply_apply]
      have harg2 : (fun j : Fin (m + 1) ↦ v (σ (Fin.natAdd 1 j))) =
          fun j ↦ v (e.symm ((pe σ) j.succ)) := by
        funext j
        rw [← he_succ, Equiv.symm_apply_apply]
      rw [harg1, harg2]
    have hdec :
        (∑ τ : Equiv.Perm (Fin (m + 2)), Equiv.Perm.sign τ •
          (φ.1 p ![v (e.symm (τ 0))] * ψ.1 p (fun j ↦ v (e.symm (τ j.succ))))) =
        ∑ q : Fin (m + 2) × Equiv.Perm (Fin (m + 1)),
          Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm q.1 q.2) •
            (φ.1 p ![v (e.symm (Equiv.Perm.decomposeFin'Symm q.1 q.2 0))] *
              ψ.1 p (fun j ↦ v (e.symm (Equiv.Perm.decomposeFin'Symm q.1 q.2 j.succ)))) :=
      Fintype.sum_equiv Equiv.Perm.decomposeFin' _ _ fun τ ↦ by
        rw [← Equiv.Perm.decomposeFin'_symm, Equiv.symm_apply_apply]
    rw [heq, hdec, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have htail : ∑ i : Fin (m + 1), ∑ τ : Equiv.Perm (Fin (m + 1)),
        Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm i.succ τ) •
          (φ.1 p ![v (e.symm (Equiv.Perm.decomposeFin'Symm i.succ τ 0))] *
            ψ.1 p (fun j ↦ v (e.symm (Equiv.Perm.decomposeFin'Symm i.succ τ j.succ)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [Equiv.Perm.decomposeFin'Symm_zero]
      have hi : e.symm i.succ = Fin.natAdd 1 i := by
        simp [e, Fin.ext_iff, Nat.add_comm]
      rw [hi, hzero i, zero_mul, smul_zero]
    rw [htail, add_zero]
    have hzeroTerm : ∀ τ : Equiv.Perm (Fin (m + 1)),
        Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm 0 τ) •
          (φ.1 p ![v (e.symm (Equiv.Perm.decomposeFin'Symm 0 τ 0))] *
            ψ.1 p (fun j ↦ v (e.symm (Equiv.Perm.decomposeFin'Symm 0 τ j.succ)))) =
        φ.1 p ![v (Fin.castAdd (m + 1) 0)] * ψ.1 p (fun j ↦ v (Fin.natAdd 1 j)) := fun τ ↦ by
      rw [Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.decomposeFin'Symm_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Equiv.Perm.decomposeFin'Symm_succ,
        Fin.succAbove_zero]
      have h0 : e.symm (0 : Fin (m + 2)) = Fin.castAdd (m + 1) 0 := by simp [e, Fin.ext_iff]
      have hsucc : ∀ k : Fin (m + 1), e.symm (τ k).succ = Fin.natAdd 1 (τ k) := fun k ↦ by
        simp [e, Fin.ext_iff, Nat.add_comm]
      have halt : ψ.1 p (fun j ↦ v (Fin.natAdd 1 (τ j))) =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ψ.1 p (fun j ↦ v (Fin.natAdd 1 j)) := by
        have hm := (ψ.1 p).toAlternatingMap.map_perm (fun j ↦ v (Fin.natAdd 1 j)) τ
        change ψ.1 p ((fun j ↦ v (Fin.natAdd 1 j)) ∘ τ) =
          (Equiv.Perm.sign τ : ℤ) • ψ.1 p (fun j ↦ v (Fin.natAdd 1 j)) at hm
        simpa [Function.comp_def, zsmul_eq_mul] using hm
      rw [h0, show (fun j ↦ v (e.symm (τ j).succ)) = fun j ↦ v (Fin.natAdd 1 (τ j)) from
        funext fun j ↦ by rw [hsucc], halt]
      rw [Units.smul_def, zsmul_eq_mul]
      have hsign2 : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
        have hu : ((Equiv.Perm.sign τ : ℤ)) * ((Equiv.Perm.sign τ : ℤ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
        exact_mod_cast hu
      calc
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (φ.1 p ![v (Fin.castAdd (m + 1) 0)] *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ψ.1 p (fun j ↦ v (Fin.natAdd 1 j))))
            = (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
                (φ.1 p ![v (Fin.castAdd (m + 1) 0)] *
                  ψ.1 p (fun j ↦ v (Fin.natAdd 1 j))) := by ring
        _ = φ.1 p ![v (Fin.castAdd (m + 1) 0)] * ψ.1 p (fun j ↦ v (Fin.natAdd 1 j)) := by
              rw [hsign2, one_mul]
    simp only [hzeroTerm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_one, Nat.cast_one, one_mul, nsmul_eq_mul, smul_eq_mul]
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [hfac]

/-- The standard spacetime volume 4-form `μ = dt ∧ dx₁ ∧ dx₂ ∧ dx₃` on `Spacetime`, sending a
4-tuple `(v₀, v₁, v₂, v₃)` to the determinant of its `(t, x₁, x₂, x₃)` coordinate matrix. -/
def spacetimeVolumeForm : SmoothForm 𝓘(ℝ, Spacetime) Spacetime ℝ 4 :=
  TauCeti.SmoothForm.const (AlternatingMap.toContinuousAlternatingMap spacetimeBasis.det)

/-- Evaluation of `spacetimeVolumeForm` on four tangent vectors is the determinant of the `4 × 4`
matrix of `(t, x₁, x₂, x₃)` coordinates. -/
theorem spacetimeVolumeForm_apply (p : Spacetime)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Spacetime) p) :
    spacetimeVolumeForm.1 p v =
      Matrix.det (Matrix.of fun i : Fin 4 ↦
        ![(NormedSpace.fromTangentSpace p (v i)).1,
          (NormedSpace.fromTangentSpace p (v i)).2 0,
          (NormedSpace.fromTangentSpace p (v i)).2 1,
          (NormedSpace.fromTangentSpace p (v i)).2 2]) := by
  rw [spacetimeVolumeForm, TauCeti.SmoothForm.const_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, spacetimeBasis,
    Module.Basis.ofEquivFun_repr_apply]
  fin_cases j <;> rfl

/-- The standard volume form is normalized to `1` on the coordinate frame
`(∂/∂t, ∂/∂x₁, ∂/∂x₂, ∂/∂x₃)`. -/
@[simp]
theorem spacetimeVolumeForm_basis (p : Spacetime) :
    spacetimeVolumeForm.1 p
      (fun i : Fin 4 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (![dtVec, dxVec 0, dxVec 1, dxVec 2] i)) = 1 := by
  rw [spacetimeVolumeForm, TauCeti.SmoothForm.const_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ← spacetimeBasis_eq_vec]
  exact spacetimeBasis.det_self

/-- The standard volume form equals the iterated wedge product `dt ∧ dx₁ ∧ dx₂ ∧ dx₃`. -/
theorem spacetimeVolumeForm_eq_wedge :
    spacetimeVolumeForm =
      TauCeti.SmoothForm.wedge dtForm
        (TauCeti.SmoothForm.wedge (dxForm 0)
          (TauCeti.SmoothForm.wedge (dxForm 1) (dxForm 2))) := by
  ext p v
  let b : Fin 4 → TangentSpace 𝓘(ℝ, Spacetime) p :=
    fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (spacetimeBasis i)
  let B : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Spacetime) p) :=
    spacetimeBasis.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toLinearEquiv
  have hB : ⇑B = b := rfl
  have h1 : (spacetimeVolumeForm.1 p).toAlternatingMap =
      ((spacetimeVolumeForm.1 p).toAlternatingMap b) • B.det := by
    simpa [hB] using (spacetimeVolumeForm.1 p).toAlternatingMap.eq_smul_basis_det B
  let W := TauCeti.SmoothForm.wedge dtForm
    (TauCeti.SmoothForm.wedge (dxForm 0)
      (TauCeti.SmoothForm.wedge (dxForm 1) (dxForm 2)))
  have hw := (W.1 p).toAlternatingMap.eq_smul_basis_det B
  have hb_eq : b = fun i : Fin 4 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
      (![dtVec, dxVec 0, dxVec 1, dxVec 2] i) := by
    funext i; simp [b, spacetimeBasis_eq_vec]
  have hval23 : (TauCeti.SmoothForm.wedge (dxForm 1) (dxForm 2)).1 p
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 1),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 2)] = 1 := by
    rw [TauCeti.SmoothForm.wedge_apply_one_one]
    simp
  have hval123 : (TauCeti.SmoothForm.wedge (dxForm 0)
      (TauCeti.SmoothForm.wedge (dxForm 1) (dxForm 2))).1 p
        (fun j : Fin 3 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
          (![dxVec 0, dxVec 1, dxVec 2] j)) = 1 := by
    rw [wedge_one_apply_of_tail_zero (dxForm 0) _ p _
      (fun j ↦ by fin_cases j <;> simp)]
    have htail_eq : (fun j : Fin 2 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (![dxVec 0, dxVec 1, dxVec 2] (Fin.natAdd 1 j))) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 1),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 2)] := by
      funext j; fin_cases j <;> rfl
    have hhead_eq :
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
            (![dxVec 0, dxVec 1, dxVec 2] (Fin.castAdd 2 0))] =
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 0)] := rfl
    rw [hhead_eq, htail_eq, dxForm_dxVec]
    simpa using hval23
  have hval : W.1 p b = 1 := by
    rw [hb_eq]
    rw [wedge_one_apply_of_tail_zero dtForm _ p _
      (fun j ↦ by fin_cases j <;> simp)]
    have htail_eq : (fun j : Fin 3 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (![dtVec, dxVec 0, dxVec 1, dxVec 2] (Fin.natAdd 1 j))) =
        fun j : Fin 3 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
          (![dxVec 0, dxVec 1, dxVec 2] j) := by
      funext j; fin_cases j <;> rfl
    rw [show ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (![dtVec, dxVec 0, dxVec 1, dxVec 2] (Fin.castAdd 3 0))] =
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm dtVec] from rfl,
      htail_eq, dtForm_dtVec, hval123, one_mul]
  have h1val : (spacetimeVolumeForm.1 p).toAlternatingMap b = 1 := by
    change spacetimeVolumeForm.1 p b = 1
    rw [hb_eq, spacetimeVolumeForm_basis]
  have hWval : (W.1 p).toAlternatingMap b = 1 := hval
  rw [← ContinuousAlternatingMap.coe_toAlternatingMap, h1, h1val, one_smul]
  rw [← ContinuousAlternatingMap.coe_toAlternatingMap, hw, hB, hWval, one_smul]

/-- Pullback of the standard volume form under `spacetimeDilationMap L` is `L ^ 4 • μ`. -/
theorem mpullback_spacetimeVolumeForm (L : ℝ) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationMap L) (contDiff_spacetimeDilationMap L)
        spacetimeVolumeForm =
      (L ^ 4) • spacetimeVolumeForm := by
  ext p v
  rw [TauCeti.SmoothForm.mpullback_apply]
  change (spacetimeVolumeForm.1 (spacetimeDilationMap L p))
      (fun i ↦ mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v i)) =
    L ^ 4 * spacetimeVolumeForm.1 p v
  rw [spacetimeVolumeForm, TauCeti.SmoothForm.const_apply, TauCeti.SmoothForm.const_apply]
  have hft : ∀ i : Fin 4, NormedSpace.fromTangentSpace (spacetimeDilationMap L p)
      (mfderiv 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) (spacetimeDilationMap L) p (v i)) =
      L • NormedSpace.fromTangentSpace p (v i) := fun i ↦ by
    rw [mfderiv_spacetimeDilationMap_apply]
    rfl
  simp only [hft]
  have hm :=
    (AlternatingMap.toContinuousAlternatingMap spacetimeBasis.det).toMultilinearMap.map_smul_univ
      (fun _ : Fin 4 ↦ L) (fun i ↦ NormedSpace.fromTangentSpace p (v i))
  simpa [Fin.prod_univ_four] using hm

/-- Pullback of the standard volume form under `spacetimeDilationAmbient L hL` is `L ^ 4 • μ`. -/
theorem mpullback_spacetimeDilationAmbient_spacetimeVolumeForm (L : ℝ) (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL)
        (spacetimeDilationAmbient L hL).contMDiff spacetimeVolumeForm =
      (L ^ 4) • spacetimeVolumeForm :=
  mpullback_spacetimeVolumeForm L

/-- Pullback of the standard volume form under `(spacetimeDilationAmbient L hL).symm` is
`L⁻¹ ^ 4 • μ`. -/
theorem mpullback_spacetimeDilationAmbient_symm_spacetimeVolumeForm (L : ℝ) (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL).symm
        (spacetimeDilationAmbient L hL).symm.contMDiff spacetimeVolumeForm =
      (L⁻¹ ^ 4) • spacetimeVolumeForm :=
  mpullback_spacetimeVolumeForm L⁻¹

/-- For `L > 0`, the pullback of the standard volume form evaluated on the standard coordinate
frame `(∂_t, ∂_{x_1}, ∂_{x_2}, ∂_{x_3})` equals `L ^ 4 > 0`, so dilation preserves spacetime
orientation. -/
theorem spacetimeVolumeForm_orientation_preserving {L : ℝ} (hL : 0 < L) (p : Spacetime) :
    0 < (TauCeti.SmoothForm.mpullback (spacetimeDilationAmbient L hL)
        (spacetimeDilationAmbient L hL).contMDiff spacetimeVolumeForm).1 p
      ![(NormedSpace.fromTangentSpace p).symm dtVec,
        (NormedSpace.fromTangentSpace p).symm (dxVec 0),
        (NormedSpace.fromTangentSpace p).symm (dxVec 1),
        (NormedSpace.fromTangentSpace p).symm (dxVec 2)] := by
  rw [mpullback_spacetimeDilationAmbient_spacetimeVolumeForm]
  change L ^ 4 * spacetimeVolumeForm.1 p
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm dtVec,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 0),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 1),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 2)] > 0
  have hvec : ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm dtVec,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 0),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 1),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (dxVec 2)] =
      fun i : Fin 4 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
        (![dtVec, dxVec 0, dxVec 1, dxVec 2] i) := by
    funext i; fin_cases i <;> rfl
  rw [hvec, spacetimeVolumeForm_basis, mul_one]
  exact pow_pos hL 4

/-- Restriction of the standard spacetime volume 4-form to an open spacetime domain `U`. -/
def spacetimeVolumeFormOn (U : Opens Spacetime) : SmoothForm 𝓘(ℝ, Spacetime) U ℝ 4 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → Spacetime) contMDiff_subtype_val
    spacetimeVolumeForm

/-- On open domains `I × Ω`, pullback of the volume form under `spacetimeDilation I Ω L hL`
multiplies by `L ^ 4`. -/
theorem mpullback_spacetimeDilation_spacetimeVolumeFormOn (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L) :
    TauCeti.SmoothForm.mpullback (spacetimeDilation I Ω L hL)
        (spacetimeDilation I Ω L hL).contMDiff (spacetimeVolumeFormOn (dilatedDomain I Ω L)) =
      (L ^ 4) • spacetimeVolumeFormOn (spacetimeDomain I Ω) := by
  rw [spacetimeVolumeFormOn, TauCeti.SmoothForm.mpullback_mpullback]
  have heq : TauCeti.SmoothForm.mpullback
      ((Subtype.val : ↥(dilatedDomain I Ω L) → Spacetime) ∘ spacetimeDilation I Ω L hL)
      (contMDiff_subtype_val.comp (spacetimeDilation I Ω L hL).contMDiff) spacetimeVolumeForm =
      TauCeti.SmoothForm.mpullback
        (spacetimeDilationMap L ∘ (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime))
        ((contDiff_spacetimeDilationMap L).comp contMDiff_subtype_val) spacetimeVolumeForm := rfl
  rw [heq, ← TauCeti.SmoothForm.mpullback_mpullback
      (Subtype.val : ↥(spacetimeDomain I Ω) → Spacetime) (spacetimeDilationMap L)
      contMDiff_subtype_val (contDiff_spacetimeDilationMap L) spacetimeVolumeForm,
    mpullback_spacetimeVolumeForm, map_smul]
  rfl

/-! ### Theorem 2.5: One-Parameter Group Structure and Joint Smoothness -/

/-- Composition law for spacetime dilations: `ϕ_{L₁} ∘ ϕ_{L₂} = ϕ_{L₁ * L₂}`. -/
@[simp]
theorem spacetimeDilationMap_comp (L₁ L₂ : ℝ) :
    spacetimeDilationMap L₁ ∘ spacetimeDilationMap L₂ = spacetimeDilationMap (L₁ * L₂) := by
  funext p
  simp [spacetimeDilationMap_apply, mul_smul]

/-- Identity law for spacetime dilations: `ϕ₁ = id`. -/
@[simp]
theorem spacetimeDilationMap_one : spacetimeDilationMap 1 = id := by
  funext p
  simp [spacetimeDilationMap_apply]

/-- Left inverse law for spacetime dilations when `L ≠ 0`. -/
theorem spacetimeDilationMap_inv {L : ℝ} (hL : L ≠ 0) :
    spacetimeDilationMap L⁻¹ ∘ spacetimeDilationMap L = id := by
  funext p
  simp [spacetimeDilationMap_apply, inv_smul_smul₀ hL]

/-- Right inverse law for spacetime dilations when `L ≠ 0`. -/
theorem spacetimeDilationMap_inv_right {L : ℝ} (hL : L ≠ 0) :
    spacetimeDilationMap L ∘ spacetimeDilationMap L⁻¹ = id := by
  funext p
  simp [spacetimeDilationMap_apply, smul_inv_smul₀ hL]

/-- Diffeomorphism composition law on `Spacetime`. -/
@[simp]
theorem spacetimeDilationAmbient_trans {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (spacetimeDilationAmbient L₂ hL₂).trans (spacetimeDilationAmbient L₁ hL₁) =
      spacetimeDilationAmbient (L₁ * L₂) (mul_pos hL₁ hL₂) := by
  apply Diffeomorph.ext
  intro p
  simp [mul_smul]

/-- Diffeomorphism identity law on `Spacetime`. -/
@[simp]
theorem spacetimeDilationAmbient_one :
    spacetimeDilationAmbient 1 one_pos =
      (1 : Spacetime ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ Spacetime) := by
  apply Diffeomorph.ext
  intro p
  simp

/-- Diffeomorphism inverse law on `Spacetime`. -/
@[simp]
theorem spacetimeDilationAmbient_symm {L : ℝ} (hL : 0 < L) :
    (spacetimeDilationAmbient L hL).symm = spacetimeDilationAmbient L⁻¹ (inv_pos.mpr hL) := by
  apply Diffeomorph.ext
  intro p
  rfl

/-- Composition law for `spacetimeDilationSelf` on a dilation-invariant domain. -/
@[simp]
theorem spacetimeDilationSelf_trans (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (spacetimeDilationSelf I Ω hInv L₂ hL₂).trans (spacetimeDilationSelf I Ω hInv L₁ hL₁) =
      spacetimeDilationSelf I Ω hInv (L₁ * L₂) (mul_pos hL₁ hL₂) := by
  apply Diffeomorph.ext
  intro p
  apply Subtype.ext
  simp [mul_smul]

/-- Identity law for `spacetimeDilationSelf` on a dilation-invariant domain. -/
@[simp]
theorem spacetimeDilationSelf_one (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) :
    spacetimeDilationSelf I Ω hInv 1 one_pos =
      (1 : ↥(spacetimeDomain I Ω) ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯
        ↥(spacetimeDomain I Ω)) := by
  apply Diffeomorph.ext
  intro p
  apply Subtype.ext
  simp

/-- The one-parameter group homomorphism from `(ℝ_{>0}, *)` to the self-diffeomorphism group of
`Spacetime`. -/
def spacetimeDilationHom :
    {L : ℝ // 0 < L} →* (Spacetime ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ Spacetime) where
  toFun L := spacetimeDilationAmbient L.1 L.2
  map_one' := spacetimeDilationAmbient_one
  map_mul' L₁ L₂ := by
    apply Diffeomorph.ext
    intro p
    simp [mul_smul]

/-- Evaluation of `spacetimeDilationHom`. -/
@[simp]
theorem spacetimeDilationHom_apply (L : {L : ℝ // 0 < L}) :
    spacetimeDilationHom L = spacetimeDilationAmbient L.1 L.2 :=
  rfl

/-- The one-parameter group homomorphism from `(ℝ_{>0}, *)` to the self-diffeomorphism group of a
dilation-invariant open domain `spacetimeDomain I Ω`. -/
def spacetimeDilationSelfHom (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) :
    {L : ℝ // 0 < L} →*
      (↥(spacetimeDomain I Ω) ≃ₘ^∞⟮𝓘(ℝ, Spacetime), 𝓘(ℝ, Spacetime)⟯ ↥(spacetimeDomain I Ω)) where
  toFun L := spacetimeDilationSelf I Ω hInv L.1 L.2
  map_one' := spacetimeDilationSelf_one I Ω hInv
  map_mul' L₁ L₂ := by
    apply Diffeomorph.ext
    intro p
    apply Subtype.ext
    simp [mul_smul]

/-- Evaluation of `spacetimeDilationSelfHom`. -/
@[simp]
theorem spacetimeDilationSelfHom_apply (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) (L : {L : ℝ // 0 < L}) :
    spacetimeDilationSelfHom I Ω hInv L = spacetimeDilationSelf I Ω hInv L.1 L.2 :=
  rfl

/-- Joint smoothness of `(L, p) ↦ ϕ_L(p)` on `ℝ × Spacetime`. -/
theorem contDiff_spacetimeDilation_joint :
    ContDiff ℝ ∞ (fun q : ℝ × Spacetime ↦ spacetimeDilationMap q.1 q.2) :=
  contDiff_fst.smul contDiff_snd

/-- Joint manifold smoothness of `(L, p) ↦ ϕ_L(p)` on `ℝ × Spacetime`. -/
theorem contMDiff_spacetimeDilation_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Spacetime)) 𝓘(ℝ, Spacetime) ∞
      (fun q : ℝ × Spacetime ↦ spacetimeDilationMap q.1 q.2) :=
  contMDiff_fst.smul contMDiff_snd

/-! ### Proposition 2.6: Infinitesimal Generator and Flow -/

/-- The infinitesimal generator vector field `X_dil(t, x) = t ∂/∂t + x_i ∂/∂x_i` of spacetime
dilation. -/
def dilationGenerator (p : Spacetime) : Spacetime :=
  p

/-- Defining characterization of `dilationGenerator`. -/
theorem dilationGenerator_def (p : Spacetime) : dilationGenerator p = p :=
  rfl

/-- Pointwise evaluation of `dilationGenerator`. -/
@[simp]
theorem dilationGenerator_apply (p : Spacetime) : dilationGenerator p = p :=
  rfl

/-- Coordinate basis expansion `X_dil(t, x) = t ∂/∂t + ∑ i, x_i ∂/∂x_i`. -/
theorem dilationGenerator_eq_sum (p : Spacetime) :
    dilationGenerator p = p.1 • dtVec + ∑ i : Fin 3, p.2 i • dxVec i := by
  refine Prod.ext ?_ (PiLp.ext fun j ↦ ?_)
  · simp [dtVec_fst, dxVec_fst, Fin.sum_univ_three]
  · fin_cases j <;> simp [dtVec_snd, dxVec_snd, Fin.sum_univ_three]

/-- Smoothness of the infinitesimal generator section on `Spacetime`. -/
theorem contMDiff_dilationGenerator (n : ℕ∞) :
    ContMDiff 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime).tangent n
      (fun p : Spacetime ↦
        (⟨p, dilationGenerator p⟩ : TangentBundle 𝓘(ℝ, Spacetime) Spacetime)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id

/-- Differentiating `L ↦ ϕ_L(p)` at `L = 1` recovers the infinitesimal generator `X_dil(p)`. -/
theorem hasDerivAt_spacetimeDilationMap_one (p : Spacetime) :
    HasDerivAt (fun L : ℝ ↦ spacetimeDilationMap L p) (dilationGenerator p) 1 := by
  have h1 : HasDerivAt (fun L : ℝ ↦ L * p.1) p.1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.1
  have h2 : HasDerivAt (fun L : ℝ ↦ L • p.2) p.2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.2
  exact h1.prodMk h2

/-- The global flow `s ↦ ϕ_{exp s}(p)` of the dilation generator on `Spacetime`. -/
def dilationFlow (s : ℝ) (p : Spacetime) : Spacetime :=
  spacetimeDilationMap (Real.exp s) p

/-- Defining characterization of `dilationFlow`. -/
theorem dilationFlow_def (s : ℝ) (p : Spacetime) :
    dilationFlow s p = spacetimeDilationMap (Real.exp s) p :=
  rfl

/-- Pointwise evaluation of `dilationFlow`. -/
@[simp]
theorem dilationFlow_apply (s : ℝ) (p : Spacetime) :
    dilationFlow s p = Real.exp s • p :=
  rfl

/-- The dilation flow fixes every point at time `0`. -/
theorem dilationFlow_zero (p : Spacetime) : dilationFlow 0 p = p := by
  simp [dilationFlow]

/-- Group law `dilationFlow (s₁ + s₂) p = dilationFlow s₁ (dilationFlow s₂ p)`. -/
theorem dilationFlow_add (s₁ s₂ : ℝ) (p : Spacetime) :
    dilationFlow (s₁ + s₂) p = dilationFlow s₁ (dilationFlow s₂ p) := by
  simp [Real.exp_add, mul_smul]

/-- The dilation flow solves the ODE `d/ds (Fl_s(p)) = X_dil(Fl_s(p))`. -/
theorem hasDerivAt_dilationFlow (s : ℝ) (p : Spacetime) :
    HasDerivAt (fun r : ℝ ↦ dilationFlow r p) (dilationGenerator (dilationFlow s p)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp r * p.1) (Real.exp s * p.1) s :=
    (Real.hasDerivAt_exp s).mul_const p.1
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp r • p.2) (Real.exp s • p.2) s :=
    (Real.hasDerivAt_exp s).smul_const p.2
  exact h1.prodMk h2

/-- Each orbit `s ↦ dilationFlow s p` is a global manifold integral curve of `dilationGenerator`. -/
theorem isMIntegralCurve_dilationFlow (p : Spacetime) :
    IsMIntegralCurve (I := 𝓘(ℝ, Spacetime)) (fun s : ℝ ↦ dilationFlow s p) dilationGenerator :=
  fun s ↦ (hasDerivAt_dilationFlow s p).hasFDerivAt.hasMFDerivAt

/-- The infinitesimal dilation generator is a complete vector field on `Spacetime`. -/
theorem isCompleteVectorField_dilationGenerator :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, Spacetime)) dilationGenerator :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun p ↦
    ⟨fun s ↦ dilationFlow s p, dilationFlow_zero p, isMIntegralCurve_dilationFlow p⟩

/-- The maximal flow domain of `dilationGenerator` is all of `ℝ × Spacetime`. -/
@[simp]
theorem flowDomain_dilationGenerator :
    TauCeti.flowDomain (I := 𝓘(ℝ, Spacetime)) dilationGenerator = Set.univ :=
  isCompleteVectorField_dilationGenerator.flowDomain_eq_univ

/-- The explicit flow `dilationFlow s p = ϕ_{exp s}(p)` coincides with `TauCeti.flowOf` of the
infinitesimal generator `dilationGenerator` on `Spacetime`. -/
theorem dilationFlow_eq_flowOf (s : ℝ) (p : Spacetime) :
    dilationFlow s p = TauCeti.flowOf (I := 𝓘(ℝ, Spacetime)) dilationGenerator s p := by
  have h := TauCeti.flowOf_eq_of_isMIntegralCurve (I := 𝓘(ℝ, Spacetime))
    (contMDiff_dilationGenerator 1) (isMIntegralCurve_dilationFlow p) s
  simpa [dilationFlow_zero] using h.symm

end Papers.arxiv_2609_11566

end
